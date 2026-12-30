> [Support independent formalization work](https://github.com/sponsors/staccDOTsol)

# Park–Pham bounds with adaptive halving

The smallest coefficient treated here is **K = 7**. Let H be a finite
hypergraph with edge sizes bounded by an integer l ≥ 1. Assume
0 < q < 1, H is [not q-small](ASSUMPTIONS.md), and 0 < eps < 1.
For a sample X_p including each vertex independently with probability p,
the target is

```
Pr[∃ S ∈ H, S ⊆ X_p] > 1 − eps
when min(1, K q log₂(l/eps)) ≤ p ≤ 1.
```

[Bell (2023), Theorem 3](https://arxiv.org/pdf/2210.03691v2#page=2)
uses 48 in front of `q log₂(l/eps)` with l the largest edge size.
The ratio `48/7` compares these two coefficients before capping p at 1.
It says nothing about the ratio of actual thresholds or the optimal K.

## What is checked

The [sampling proof](ASSUMPTIONS.md) and [coverage proof](COVERAGE.md)
connect the target to numerical inequalities. Python generates and
independently replays the finite tree ledgers. Each finite box covers
an interval of `x = log₂(1/eps)`. The remaining x and rank ranges use
analytic bounds. The table lists upper bounds on `K/ln 2` and on the
finite boxes' failure probability divided by eps.

| Report | Natural-log coefficient ≤ | Evidence | Largest box failure / eps ≤ |
|---|---:|---|---:|
| [K = 7 exact depth](REPORT_K7.md) | 10.0989 | [1,392 boxes](cert_pp_k7_fulltree_exact.json) | 0.998999986 |
| [K = 7 second partition](REPORT_K7.md) | 10.0989 | [3,536 boxes](cert_pp_k7_tree.json) | 0.998999987 |
| [K = 8 full tree](REPORT_K8.md) | 11.5416 | [500 boxes](cert_pp_k8_fulltree.json) | 0.998999951 |
| [K = 8 second partition](REPORT_K8.md) | 11.5416 | [884 boxes](cert_pp_k8_tree.json) | 0.998999981 |
| [K = 9](REPORT_K9.md) | 12.9843 | [627 boxes](cert_pp_k9.json) | 0.998999984 |
| [K = 10](REPORT_K10.md) | 14.4270 | [287 boxes](cert_pp_k10.json) | 0.998999963 |
| [K = 12](REPORT.md) | 17.3124 | [12,348 pairs](cert_pp_k12.json) | Uniform binomial proof |

For each finite interval the [tree generator](pp_tree.py) first tries
up to three round counts near a price of 6. It widens the search to
the full candidate list and more reserves if the first pass fails
to get below 99% of the left-endpoint limit. Either pass can stop
as soon as it gets below half that limit. Both use the same directed
integer recurrence. [Replay](ci/replay_tree.py) checks every selected
witness against the right-endpoint tolerance using independent
upper and lower enclosures.

The [exact-depth calculation](certify_pp_k7_fulltree_exact.py) uses
individual ranks 2…79, then 80…127 and full bit-length groups through
2³⁷−1. For groups starting at 80, 128, 256 and 512 it uses the
[0.58 power split](COVERAGE.md#path-budget) and explicit high-level
loss maxima through rank 511. Other groups use square roots and
geometric high-level bounds. The older 2,375-box summary lacked
per-box witnesses and truncated bounds. The ledger supersedes it.

[ParkPhamK7.lean](ParkPhamK7.lean) proves the integer inequalities
for both K = 7 rank tails, using `bit_length(l) ≥ 38` and
`ceil(log₂ l) ≥ 43` respectively, and a conditional path-product
induction. Lean also checks the adaptive comparison for finite
equiprobable outcomes, level coverage, product arithmetic and the
K = 12 finite comparisons. Python checks the finite tree boxes.
The reduction from hypergraph sampling and the application to general
product measures remain written proofs.

## Local verification

Run from the checkout root with Python 3 and Lean 4.37.1 available via elan.

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) checks the manifest before and after execution,
compiles fresh modules with warnings fatal, and compares every compiled
theorem name and its exact transitive axiom set with the
[contract](ci/contract.json). It compares the seven regenerated
certificates byte for byte, checks their hashes and counts, and
runs independent replays against the fresh files. Each generator
emits a single JSON document on stdout using the Python standard library.

Author @staccoverflow · [MIT License](LICENSE)
