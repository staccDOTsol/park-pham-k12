# K = 7 with two adaptive rank partitions

For the [stated sampling problem](ASSUMPTIONS.md) the K = 7 target
uses `p ≥ min(1, 7 q log₂(l/eps))`. The natural-log coefficient
is at most **10.0989**. Both partitions allow every successor
from zero through half the current rank, including choices that
depend on the time spent on earlier attempts. The [coverage proof](COVERAGE.md)
explains the common comparison and how the finite boxes join the tails.

## Exact depth

The [exact-depth generator](certify_pp_k7_fulltree_exact.py) uses
`d = bit_length(l) = floor(log₂ l) + 1`. A positive child has strictly
smaller bit length, so a path visits at most d positive ranks.
The [ledger](cert_pp_k7_fulltree_exact.json) treats roots 2…79
individually, then 80…127 and the full ranges
`[2^(d−1), 2^d−1]` for d = 8…37. The grouped calculation uses a
low table through rank 63 and up to d−6 higher levels. The rank tail
starts at d = 38, i.e. l = 2³⁷. Using `log₂ l ≥ d−1` and a depth
bound of d, the sufficient inequality is
`(35/29 − 1) d ≥ 1 + 35/29 + (19/4)/(11/13)`.
Clearing denominators gives `9979 ≤ 264 d`.

Across 109 groups the 1,392 boxes have maximum upper ratio
**0.998999986** at rank 72, `76550/65536 ≤ x ≤ 112767/65536`,
with nine attempts and singleton reserve 0.17. Every group has
a positive x cutoff and a nonempty box list.

## Second partition

The [second generator](certify_pp_k7_tree.py) and its
[ledger](cert_pp_k7_tree.json) use a separate finite partition and
a tail test with `J = ceil(log₂ l)`. At a power of two, J = d−1.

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
* The rank tail starts at J = 43, i.e. l = 2⁴²+1. Here the depth
  bound is J+1. The extra level changes the sufficient inequality to
  `(35/29 − 1) J ≥ 2 + 35/29 + (19/4)/(11/13)`,
  or `11255 ≤ 264 J`.

## Shared estimates and proof boundary

Both rank tails use price 5.8, θ = 1.8 and singleton, low and high
reserves 0.140, 0.356 and 0.004. The product is at most
**26.298257548**, within the 26.30 cap. Both partitions can also use
the shared x tail at price 7.5 within finite rank groups.

[Products.lean](Products.lean) checks the product arithmetic.
[ParkPhamK7.lean](ParkPhamK7.lean) proves the integer comparisons
for the logarithm bounds, the two rank inequalities and a path-product
induction conditional on local inequalities. [Python replay](ci/replay_tree.py)
checks the finite boxes of both partitions. The application to
hypergraphs uses the written argument linked above.
