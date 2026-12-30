# K = 9 adaptive certificate

For the [stated sampling problem](ASSUMPTIONS.md) the K = 9 bound
uses `p ≥ min(1, 9 q log₂(l/eps))`. The natural-log coefficient
is at most **12.9843**.

The [generator](certify_pp_k9.py) treats roots 2…128 individually,
then 129…255 and successive bit-length groups through 2³¹.
The [ledger](cert_pp_k9.json) covers 152 groups and 627 finite
boxes. Five groups have their whole x domain covered analytically.
The maximum upper ratio is **0.998999984**, at rank 67 with
`0 ≤ x ≤ 149474/65536`, nine attempts and singleton reserve 0.15.
The [adaptive comparison](COVERAGE.md) includes all legal children.
It never discards a selected retry rate to shorten nonpower paths.

At `J = ceil(log₂ l) ≥ 32`, price 7 and θ = 1.8, the reserves in
thousandths are 112 for the singleton, 55, 149, 98, 54, 20, 8, 2, 1
for the next eight levels and 1 for the geometric remainder.
The [kernel product check](Products.lean) gives an upper enclosure of
**28.145395112**. With cap 28.33, [ParkPhamK9.lean](ParkPhamK9.lean)
proves the rational test `4157 ≤ 132 J`. The independent Python
replay checks the level rates and the finite boxes.
