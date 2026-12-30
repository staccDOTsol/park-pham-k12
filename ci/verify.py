"""Strict Lean 4.37.1 standalone module gate. Run at checkout root."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic_ns

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
ROOT = Path.cwd()
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def integrity():
    files = set()
    for directory, dirs, names in os.walk('.'):
        if directory == '.' and '.git' in dirs:
            dirs.remove('.git')
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        files.update(str(Path(directory, name)) for name in names)
    listed = set()
    for line in Path('SHA256SUMS.txt').read_text().splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  (.+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != 'SHA256SUMS.txt',
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {'SHA256SUMS.txt'}
    require(not missing, f'unlisted files {sorted(missing)}')
    require({WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain'} <= listed, 'gate files missing')
    subprocess.run(['shasum', '-a', '256', '--strict', '-c', 'SHA256SUMS.txt'], check=True)
    return listed


# Inspect compiled declarations directly. No name extraction from source
# and no matching pretty-printed messages on stdout.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let mut rows : Array Json := #[]
  for name in env.header.moduleData[idx.toNat]!.constNames do
    match (← getConstInfo name) with
    | .axiomInfo _ => throwError "custom axiom {name}"
    | .thmInfo _ =>
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {name}"
      rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
    | _ => pure ()
  IO.FS.writeFile "observed.json" (Json.arr rows).compress
"""


def compile_proofs(proofs, temp):
    require(any(proofs.values()), 'empty theorem contract')
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    lean = ['lean', '-DwarningAsError=true', '-DautoImplicit=false']
    version = subprocess.check_output(['lean', '--version'], env=env, text=True)
    require(version.startswith('Lean (version 4.37.1,'), f'unexpected Lean: {version}')
    print(version.rstrip(), flush=True)
    for path, expected in proofs.items():
        require(re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*(/[a-zA-Z][a-zA-Z0-9_]*)*\.lean', path),
                f'unsupported module path {path}')
        require(isinstance(expected, dict), f'expected theorem map in {path}')
        for name, axs in expected.items():
            require(isinstance(axs, list) and len(set(axs)) == len(axs)
                    and set(axs) <= STANDARD, f'invalid axiom contract for {name}')
        module = path[:-5].replace('/', '.')
        if re.fullmatch('ParkPhamK(7|8|9|10|12)', module):
            require(not re.search(r'^\s*(?:public\s+)?import\b', Path(path).read_text(), re.M),
                    f'{path} must remain standalone')
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        subprocess.run([*lean, '-o', path[:-5] + '.olean', path],
                       cwd=build, env=env, check=True, timeout=1200)
        probe = temp / 'BackfillAudit.lean'
        probe.write_text(PROBE.replace('MODULE', module))
        result = temp / 'observed.json'
        result.unlink(missing_ok=True)
        subprocess.run([*lean, probe.name], cwd=temp, env=env, check=True, timeout=240)
        observed = unique(json.loads(result.read_text()))
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(actual is not None and wanted is not None and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)

    # Evaluate the actual definitions from the freshly compiled modules.
    query = temp / 'Parameters.lean'
    query.write_text('import Lean\nimport Products\n'
                     '#eval IO.println (Lean.toJson (ParkPham.spec, ParkPham.productCaps)).compress\n')
    report = subprocess.run([*lean, query.name], cwd=temp, env=env, capture_output=True,
                            check=True, timeout=240)
    require(not report.stderr, report.stderr)
    return json.loads(report.stdout)


def reject_number(token):
    raise SystemExit(f'non-integer JSON number: {token}')


def parse(data):
    return json.loads(data.decode('utf-8'), object_pairs_hook=unique,
                      parse_float=reject_number, parse_constant=reject_number)


def run(src, work, args):
    start = monotonic_ns()
    result = subprocess.run([sys.executable, '-I', '-B', src, *args], cwd=work,
                            stdin=subprocess.DEVNULL, capture_output=True, timeout=1200)
    print(src, 'exit', result.returncode, 'stdout bytes', len(result.stdout),
          'stderr bytes', len(result.stderr), 'ms', (monotonic_ns() - start) // 1000000, flush=True)
    require(result.returncode == 0 and not result.stderr and result.stdout.strip(),
            f'{src} failed: {(result.stdout + result.stderr)[-2000:]!r}')
    return result.stdout


# Give each generator just its sources. No old JSON can serve as a fresh result.
def smoke(tests, files, temp):
    require(isinstance(tests, list), 'smoke must be an array')
    sources = {f for f in files if f.endswith(('.py', '.cpp'))} - {'ci/verify.py', 'pp_tree.py'}
    require(len(tests) == len(sources) and {t['source'] for t in tests} == sources,
            'companion contract must cover each entry point once')
    outputs = {f for f in files if f.endswith('.json')} - {CONTRACT}
    fresh = temp / 'fresh'
    fresh.mkdir()
    generators, replays = [], []
    expected = set()
    for test in tests:
        src = test['source']
        require(test['args'] == [] and test['stderr'] == '', f'invalid invocation {src}')
        if not src.startswith('certify_pp_'):
            require(set(test) == {'source', 'args', 'stdout', 'stderr'}, f'bad replay rule {src}')
            replays.append(test)
            continue
        require(set(test) == {'source', 'args', 'stderr', 'certificate', 'sha256', 'counts'},
                f'bad generation rule {src}')
        name = test['certificate']
        require(name == src.replace('certify_', 'cert_')[:-3] + '.json'
                and name in outputs and name not in expected, f'bad output {name}')
        expected.add(name)
        generators.append(test)
    require(expected == outputs and len(outputs) == 7, 'missing certificate')

    def generate(test):
        src, name = test['source'], test['certificate']
        work = temp / Path(src).stem
        work.mkdir()
        shutil.copyfile(src, work / src)
        if src != 'certify_pp_k12.py':
            shutil.copyfile('pp_tree.py', work / 'pp_tree.py')
        raw = run(src, work, test['args'])
        require(raw == Path(name).read_bytes(), f'{name} differs from fresh output')
        require(hashlib.sha256(raw).hexdigest() == test['sha256'], f'unreviewed {name}')
        data = parse(raw)
        require(data['ok'] is True, f'rejected certificate {name}')
        if name == 'cert_pp_k12.json':
            rows = data['subcase_1b_finite']
            counts = [len(rows['rows_I_ratio8_hi_scaled']), rows['active'], len(rows['empty_I_s'])]
        else:
            counts = [len(data['groups']), sum(len(g['boxes']) for g in data['groups']),
                      max(b[-1] for g in data['groups'] for b in g['boxes'])]
        require(counts == test['counts'] and all(n > 0 for n in counts), f'{name} counts {counts}')
        (fresh / name).write_bytes(raw)
        print(name, 'byte-identical', counts, flush=True)
        return name, data

    def replay(test):
        src = test['source']
        data = run(str(ROOT / src), fresh, test['args']).decode('utf-8')
        require(data == test['stdout'], f'{src} unexpected stdout {data[:1000]!r}')
        print(data, end='', flush=True)

    # Each generator has its own empty workspace. Finish and validate every
    # output before the read-only replays can see the fresh ledgers.
    with ThreadPoolExecutor(max_workers=3) as workers:
        ledgers = dict(workers.map(generate, generators))
        list(workers.map(replay, replays))
    return ledgers


def bind(params, ledgers):
    specs, products = params
    require([row[0] for row in specs] == [7, 8, 9, 10, 12, 7, 7] and len(products) == 5,
            'incomplete Lean parameters')
    for name, data in ledgers.items():
        if name == 'cert_pp_k12.json':
            require(data['spec'] == specs[4], 'K12 Lean parameter mismatch')
        else:
            product = data['K'] - 7
            # The exact-depth partition has its own threshold, but shares
            # the K=7 product arithmetic with the ceil-log partition.
            row = 6 if name == 'cert_pp_k7_fulltree_exact.json' else product
            require(data['tail'] == {'spec': specs[row], 'C_hi': products[product]}
                    and data['x_tail'] == {'spec': specs[5], 'C_hi': products[4]},
                    f'{name} Lean parameters or product differ')
    print(f'All {len(ledgers)} ledgers match compiled Lean parameters and product bounds.', flush=True)


def main():
    require(not sys.flags.optimize and len(sys.argv) == 1, 'run python3 -I -B ci/verify.py')
    files = integrity()
    manifest = Path('SHA256SUMS.txt').read_bytes()
    require(Path('lean-toolchain').read_text().strip() == PIN, 'wrong Lean pin')
    contract = parse(Path(CONTRACT).read_bytes())
    require(contract.keys() == {'proofs', 'smoke'}, 'invalid contract keys')
    proofs = contract['proofs']
    require(isinstance(proofs, dict) and set(proofs) == {f for f in files if f.endswith('.lean')},
            'proofs must enumerate every Lean source exactly once')
    with tempfile.TemporaryDirectory() as scratch, ThreadPoolExecutor(max_workers=1) as pool:
        temp = Path(scratch)
        replay = pool.submit(smoke, contract['smoke'], files, temp)
        params = compile_proofs(proofs, temp)
        bind(params, replay.result())
    require(Path('SHA256SUMS.txt').read_bytes() == manifest, 'manifest changed')
    require(integrity() == files, 'checkout file list changed')
    print('PASS: Lean, exact regeneration, independent replay and checkout integrity')


if __name__ == '__main__':
    main()
