"""Exercise rejection and rounding boundaries against the actual certificates."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sys

if not __debug__ or len(sys.argv) != 1:
    raise SystemExit("run python3 -I -B ci/regressions.py")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import pp_tree as gen
import replay_tree as replay
import replay_k12


def require(ok, label):
    if not ok:
        raise ValueError(label)


def rejected(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise ValueError("accepted damaged evidence")


def arithmetic():
    # Check every Pascal transition up to the largest individual rank.
    p = gen.R**2
    for price in (6, 7):
        table = gen.losses(265, price, 1)
        weights, _ = gen.weights(table, True)
        for n in range(2, 266):
            num = sum(comb(n, t) * price**(n-t) for t in range(n//2+1, n+1))
            require(num * p <= table[n] * price**n, "loss underestimated")
            w = weights[n]
            require((w-1)**2 < table[n] <= w*w, "square root")
        require(table[3] > table[4], "parity")
    parent = gen.R // 2
    for _, root in gen.ROOTS:
        require(root**2 <= parent * gen.R < (root+1)**2, "epsilon root")
        parent = root

    # Exercise the wider witness search at the real K=7 rank-8 left edge.
    f, bits, (rounds, m0, mh) = gen.witness(7, 8, 8, True, 3*gen.GRID, 0, wide_only=True)
    with replay.localcontext(replay.UP):
        length = replay.DOWN.divide(21, rounds)
        failure = replay.failure(length, rounds, m0, mh, 8, True)
        require(Fraction(failure) <= Fraction(f, 1 << bits) < 1, "wide search")


def rejection():
    raw = Path('cert_pp_k8_fulltree.json').read_bytes()
    profile = 'k8_fulltree'
    for field in ('J0', 'ok', 'K_ln_upper'):
        doc = json.loads(raw)
        del doc[field]
        rejected(replay.verify_ledger, doc, profile)
    for key in ('tail', 'x_tail'):
        doc = json.loads(raw)
        doc[key]['C_hi'] -= 1
        rejected(replay.verify_ledger, doc, profile)
    for i, delta in [(0, 1), (1, -1), (2, -1), (3, 5000), (4, 1), (5, -1)]:
        doc = json.loads(raw)
        doc['groups'][0]['boxes'][0][i] += delta
        rejected(replay.verify_ledger, doc, profile)
    for key in ('lo', 'hi', 'log_floor', 'x_end'):
        doc = json.loads(raw)
        doc['groups'][0][key] += 1
        rejected(replay.verify_ledger, doc, profile)
    doc = json.loads(raw)
    del doc['groups'][0]
    rejected(replay.verify_ledger, doc, profile)
    doc = json.loads(raw)
    doc['groups'][0]['boxes'].pop()
    rejected(replay.verify_ledger, doc, profile)
    raw12 = Path('cert_pp_k12.json').read_bytes()
    doc = json.loads(raw12)
    doc['subcase_1b_finite']['rows_I_ratio8_hi_scaled'][0][1][0] -= 1
    rejected(replay_k12.replay, (json.dumps(doc, sort_keys=True, separators=(',', ':'))+'\n').encode())


if __name__ == '__main__':
    arithmetic()
    rejection()
    print("PASS integer enclosures, wide search and 18 rejected certificate mutations")
