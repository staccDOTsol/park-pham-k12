# K = 8 with two adaptive rank partitions

Under the [non-q-small hypothesis and sampling conventions](ASSUMPTIONS.md),
`p ≥ min(1, 8 q log₂(l/eps))` gives success probability greater than
`1 − eps`. The corresponding natural-log coefficient is at most
**11.5416**. The [coverage proof](COVERAGE.md) gives the conditional
recurrence, enclosure directions and reduction of continuous eps.

| Generator | Individual roots | First group | Groups | Boxes | Maximum upper ratio |
|---|---|---|---:|---:|---:|
| [Full tree](certify_pp_k8_fulltree.py) | 2…64 | 65…127 | 79 | [500](cert_pp_k8_fulltree.json) | 0.998999951 |
| [Second partition](certify_pp_k8_tree.py) | 2…128 | 129…255 | 142 | [884](cert_pp_k8_tree.json) | 0.998999981 |

Both use all children from zero through half and take the worst child
for **each remaining time** before applying high-level delays. The
largest recorded full-tree bound is at rank 61 with
`545385/65536 ≤ x ≤ 823540/65536`, 19 attempts and singleton reserve
0.15. The second partition attains its largest bound at rank 104.
Both include every integer through 2²¹. Four groups per partition
have a proven x threshold of zero.

For `J = ceil(log₂ l) ≥ 22`, the price is 5.9 and θ is 1.7. The
singleton, low and high reserves are 0.140, 0.358 and 0.002.
The product is at most **9.406649350**, within the 9.41 cap.
[ParkPhamK8.lean](ParkPhamK8.lean) proves the rational logarithm
comparisons, `1795 ≤ 84 J` and legal-path product induction.
[Products.lean](Products.lean) checks the numerical product.
The remaining finite bounds are replayed in Python.
