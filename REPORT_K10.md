# K = 10 adaptive certificate

For the [stated sampling problem](ASSUMPTIONS.md) the K = 10 bound
uses `p ≥ min(1, 10 q log₂(l/eps))`. The natural-log coefficient
is at most **14.4270**.

The [generator](certify_pp_k10.py) treats roots 2…64 individually
and uses bit-length groups from 65…127 through 2²².
The [ledger](cert_pp_k10.json) covers 80 groups with 287 finite
boxes and three groups whose entire x domain is covered analytically.
The maximum upper ratio is **0.998999963** at rank 14,
`0 ≤ x ≤ 143783/65536`, with six attempts and singleton reserve 0.15.
The [coverage proof](COVERAGE.md) accounts for all children and
history-dependent retries.

For `J = ceil(log₂ l) ≥ 23`, the price is 7.2 and θ is 1.7.
Reserves in thousandths are 130 for the singleton, 45, 125, 95,
60, 32, 8, 3, 1 for the next eight levels and 1 for the geometric
remainder. The computation maximizes the binomial sum over every
integer through rank 64, including the sixth level. The
[kernel product check](Products.lean) gives **17.998718837** as
an upper enclosure. [ParkPhamK10.lean](ParkPhamK10.lean) now
uses `18.19^5 < 2^21` together with `log₂(1.7) > 19/25`
to prove `3049 ≤ 133 J`. At J = 23 the right side is 3059.
This covers the boundary missed by the earlier J ≥ 24 argument.
