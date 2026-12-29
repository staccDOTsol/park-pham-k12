> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 8`

Author: `@staccoverflow`

## Verified Headline Theorem (`K <= 8`, Full Halving-Tree DP)

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 8 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 8`** (**`6.000x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`).
- Natural log equivalent: **`K_ln <= 11.5416`** (`8 / ln 2 <= 11.541560327`).
- **Full-tree verification status:** **`certify_pp_k8_fulltree.py`** runs the
  **full legal-path Halving-Tree DP** (`nxt in range(0, lc // 2 + 1)`) in
  **every** case (`Case 0: l = 1`, `Case 1: 2 <= l <= 64`, `Case 2: J = 7a..21`
  covering `[65, 2^21]`, `Case 3: J >= 22` covering `l > 2^21`), with **zero
  greedy-path assumptions** and **zero IEEE-754 `float` literals**
  (`AST_FLOAT_LITERALS: []`, `909` boxes, `max_pr_over_eps = 0.99999137 < 1.0`,
  independently replayed in full by two auditors).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2303.02144`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Progression & Audit Status

| Bound | Ratio vs Bell (2023) | `K_ln` | Certificate | Lean `4.37.1` (zero-import) | Status |
|---|---:|---:|---|---|---|
| Bell (E-JC 2023, Thm 3) | `1.000x` | `69.249` | `K = 48` | prior art | published |
| `K = 12` | `4.000x` | `17.3124` | `certify_pp_k12.py` (`12,348` pairs) | `ParkPhamK12.lean` (`11/14` zero-axiom) | verified (single uniform `rho`, no path assumption) |
| `K = 10` | `4.800x` | `14.4270` | `certify_pp_k10.py` (`557` boxes) | `ParkPhamK10.lean` (`13/16` zero-axiom) | Case 1 greedy path note |
| `K = 9` | `5.333x` | `12.9843` | `certify_pp_k9.py` (`1,308` boxes) | `ParkPhamK9.lean` (`13/16` zero-axiom) | Case 1 greedy path note |
| **`K = 8`** | **`6.000x`** | **`11.5416`** | **`certify_pp_k8_fulltree.py` (`909` boxes)** | **`ParkPhamK8.lean` (`10/11` zero-axiom)** | **FULL-TREE VERIFIED (headline!)** |
| `K = 7` (pending) | `6.857x` | `10.0989` | `certify_pp_k7_tree.py` (`6,630` boxes) | `ParkPhamK7.lean` (`9/10` zero-axiom) | **HOLD on Case 1 greedy path** (`Cases 0, 2, 3` & Lean verified; full-tree Case 1 pending) |

> **Honest Audit Note (Case 1 greedy-path follow-up):** During audit of a
> sibling theorem (`staccDOTsol/robust-sunflower-c6`), we caught that an
> earlier Case 1 helper (`cert_exact_l`) checked only the greedy path
> `l -> floor(l/2) -> ...`, whereas `E_exact_hi(l, L)` is non-monotone (odd
> vs even parity). **`certify_pp_k8_fulltree.py` closes this completely for
> `K = 8` (`6.000x`)**, using full legal-path Halving-Tree DP across all cases.
> The earlier `K = 7` script (`certify_pp_k7_tree.py`) remains on record while
> its full-tree Case 1/2 boundary (`J = 8a`, `9e-6` margin) is kept as an
> open follow-up.

## Contents

- **`certify_pp_k8_fulltree.py`** + **`cert_pp_k8_fulltree.json`**: canonical
  zero-`float` (`AST_FLOAT_LITERALS: []`), full Halving-Tree DP certificate for
  **`K = 8`** (`909` boxes, `max_pr_over_eps = 0.99999137` at `l=53`,
  `J_0 = 21.2956888 < 22`, `78.21s`).
- **`ParkPhamK8.lean`** (`139L`, standalone zero-import Lean `4.37.1`,
  `0` errors, **`0` warnings**, **`10/11` zero-axiom** incl.
  `halving_tree_dp_sound`, `1/11` std-3 `J0_tail_all_J_ge_22`).
- Earlier retained artifacts (left byte-for-byte intact for audit trail):
  `certify_pp_k8_tree.py`, `cert_pp_k8_tree.json`, `REPORT_K8.md`,
  `ParkPhamK7.lean`, `certify_pp_k7_tree.py`, `cert_pp_k7_tree.json`, `REPORT_K7.md`,
  `ParkPhamK9.lean`, `certify_pp_k9.py`, `cert_pp_k9.json`, `REPORT_K9.md`,
  `ParkPhamK10.lean`, `certify_pp_k10.py`, `cert_pp_k10.json`, `REPORT_K10.md`,
  `ParkPhamK12.lean`, `certify_pp_k12.py`, `cert_pp_k12.json`, `REPORT.md`.
- `ASSUMPTIONS.md`, `CHANGELOG.md`, `SHA256SUMS.txt`, `.github/FUNDING.yml`, `LICENSE`.

## Reproducing Headline `K = 8`

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK8.lean
python3 certify_pp_k8_fulltree.py
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
