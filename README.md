> [Support independent formalization work](https://github.com/sponsors/staccDOTsol)

# Park–Pham bounds with adaptive halving

The headline is **K = 7** (6.857x vs Bell 2023) for all integer ranks l ≥ 1 and all
0 < eps < 1. For a finite l-bounded hypergraph H that is not q-small
and 0 < q < 1, the target is

```
Pr[∃ S ∈ H, S ⊆ X_p] > 1 − eps
when min(1, K q log₂(l/eps)) ≤ p ≤ 1.
```

The [sampling proof](ASSUMPTIONS.md) and [coverage proof](COVERAGE.md)
connect this statement to integer inequalities. Lean checks arithmetic,
adaptive comparison, level coverage, tail thresholds, five product bounds
and all K = 12 finite comparisons. Python independently computes and
replays the finite tree certificates. The full hypergraph argument
remains a written proof.

## Local verification

From the checkout root with Python 3 and Lean 4.37.1 available via elan, run

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) checks the entire manifest before and after
execution, compiles fresh modules with warnings fatal, checks all
compiled theorem names and exact transitive axiom sets against the
[reviewed contract](ci/contract.json), and compares the six regenerated
certificates byte for byte. It replays all numerical bounds from fresh
files and checks the compiled parameters. No external Python packages
are needed. Each generator emits a single JSON document to stdout only.

| Report | Natural-log coefficient ≤ | Evidence | Largest box failure / eps ≤ |
|---|---:|---|---:|
| [K = 7 full tree](certify_pp_k7_fulltree_exact.py) | 10.0989 | [2,375 boxes](cert_pp_k7_fulltree_exact.json) | 0.99995197 |
| [K = 8 full tree](REPORT_K8.md) | 11.5416 | [500 boxes](cert_pp_k8_fulltree.json) | 0.998999951 |
| [K = 8 second partition](REPORT_K8.md) | 11.5416 | [884 boxes](cert_pp_k8_tree.json) | 0.998999981 |
| [K = 7](REPORT_K7.md) | 10.0989 | [3,536 boxes](cert_pp_k7_tree.json) | 0.998999987 |
| [K = 9](REPORT_K9.md) | 12.9843 | [627 boxes](cert_pp_k9.json) | 0.998999984 |
| [K = 10](REPORT_K10.md) | 14.4270 | [287 boxes](cert_pp_k10.json) | 0.998999963 |
| [K = 12](REPORT.md) | 17.3124 | [12,348 pairs](cert_pp_k12.json) | Uniform binomial proof |

The K = 7 ledger now covers all legal children. The previous hold
concerned a greedy-path calculation. The publication headline stays
at K = 8. See [the local P0 report](P0_FIX_RESULT.md) for the exact
verification scope. Historical timings and counts in the changelog
describe earlier versions only.

Author @staccoverflow · [MIT License](LICENSE)
