# K = 7 adaptive certificate

For the [stated sampling problem](ASSUMPTIONS.md) the K = 7 target
uses `p ≥ min(1, 7 q log₂(l/eps))`. The natural-log coefficient
is at most **10.0989**. The [generator](certify_pp_k7_tree.py)
and [ledger](cert_pp_k7_tree.json) replace the former greedy calculation.
The project retains its K = 8 headline.

* Individual roots 2…265 use every child through half, including zero.
  At price 6 the rank-three loss is 19/216, above the rank-four loss
  25/1296. The new comparison at rank eight includes both.
* The first grouped range is 266…511. The next is 512…1023.
  The [coverage proof](COVERAGE.md) shows why bit length suffices,
  including at powers of two, through 2⁴². Six groups have a proven
  x threshold of zero. The first grouped range needs 28 finite boxes.
* Across 299 groups the 3,536 finite boxes have maximum upper ratio
  **0.998999987** at rank 81, `213343/65536 ≤ x ≤ 282117/65536`,
  with 11 attempts and singleton reserve 0.17.
* From `J = ceil(log₂ l) = 43` onward, price 5.8, θ = 1.8 and
  singleton, low and high reserves 0.140, 0.356 and 0.004 give
  product at most **26.298257548**. The cap 26.30 and the logarithm
  bounds in [ParkPhamK7.lean](ParkPhamK7.lean) reduce the threshold to
  `11255 ≤ 264 J`.

[Products.lean](Products.lean) checks the product arithmetic.
[Independent replay](ci/replay_tree.py) checks all finite comparisons.
The application to hypergraphs uses the written argument linked above.
