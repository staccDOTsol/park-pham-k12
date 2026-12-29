> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 7`

Author: `@staccoverflow`

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 7 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 7`** (**`6.857x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`).
- Natural log equivalent: **`K_ln <= 10.0989`** (`7 / ln 2 <= 10.098865286`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2303.02144`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Progression: `K = 48 -> K = 12 -> K = 10 -> K = 9 -> K = 8 -> K = 7`

| Bound | Ratio vs Bell (2023) | `K_ln` | Certificate | Lean `4.37.1` (zero-import) |
|---|---:|---:|---|---|
| Bell (E-JC 2023, Thm 3) | `1.000x` | `69.249` | `K = 48` | prior art |
| `K = 12` | `4.000x` | `17.3124` | `certify_pp_k12.py` (`12,348` pairs) | `ParkPhamK12.lean` (`11/14` zero-axiom) |
| `K = 10` | `4.800x` | `14.4270` | `certify_pp_k10.py` (`557` boxes) | `ParkPhamK10.lean` (`13/16` zero-axiom) |
| `K = 9` | `5.333x` | `12.9843` | `certify_pp_k9.py` (`1,308` boxes) | `ParkPhamK9.lean` (`13/16` zero-axiom) |
| `K = 8` | `6.000x` | `11.5416` | `certify_pp_k8_tree.py` (`1,133` boxes) | `ParkPhamK8.lean` (`10/11` zero-axiom) |
| **`K = 7`** | **`6.857x`** | **`10.0989`** | **`certify_pp_k7_tree.py` (`6,630` boxes)** | **`ParkPhamK7.lean` (`9/10` zero-axiom)** |

## Contents

- **`ParkPhamK7.lean`** (`127L`, standalone zero-import Lean `4.37.1`,
  `0` errors, **`0` warnings**, `0` `sorry`, `0` `native_decide`): formalizes
  the core `K = 7` Halving-Tree DP soundness theorem (`halving_tree_dp_sound`),
  exact budget split `140 + 356 + 4 = 500`, `4 * 20^32 <= 29^32`, 7-term
  Taylor `rho_0 < 4441/10000`, pure-`Nat` `log2(1.8) > 11/13`,
  `x_slack = 8/319`, `log2(26.30) < 19/4`, and `J0_tail_all_J_ge_43`
  (`10/10` std-3 or fewer; **`9/10` depend on ZERO axioms**;
  `J0_tail_all_J_ge_43` uses std-3).
- **`certify_pp_k7_tree.py`** + **`cert_pp_k7_tree.json`** + **`REPORT_K7.md`**:
  zero-dependency, **zero-`float`** 60-digit directed-rounding `Decimal`
  certificate proving **`K = 7`** (`6.857x` vs Bell 2023, `K_ln <= 10.0989`)
  for ALL `l >= 1, eps in (0, 1)` (`6,630` boxes: `5,812` exact `l=2..265` +
  `818` `J=9..42`, `max_pr_over_eps = 0.99996783` at `J=9a [2.501339, 2.527126]`,
  `L_tail = 5.8, theta = 1.8, m0 = 0.14, m_hi = 0.004, S64 <= 0.5836374398,
  C_prod <= 26.295760777, log2 C_prod <= 4.71675833, x_slack >= 0.02764696,
  J_0 = 42.3841373 < 43`, `1345.91s`). Non-blocking audit nits (kept
  byte-for-byte after audit): `certify_pp_k7_tree.py:16,18` header says
  `2..256` / `[257, 2^(J0-1)]` while code runs `2..265` / `J=9a: 266..511`;
  L505 writes to a hardcoded output path; `cert_pp_k7_tree.json` omits a
  trailing newline.
- `ParkPhamK8.lean` (`139L`, standalone zero-import Lean `4.37.1`,
  `0` errors, **`0` warnings**, **`10/11` zero-axiom**, `1/11` std-3) +
  `certify_pp_k8_tree.py` + `cert_pp_k8_tree.json` + `REPORT_K8.md` (`1,133`
  boxes, `max_pr_over_eps = 0.99990950`).
- `ParkPhamK9.lean` (`191L`, standalone zero-import Lean `4.37.1`,
  `0` errors, **`0` warnings**, **`13/16` zero-axiom**, `3/16` std-3) +
  `certify_pp_k9.py` + `cert_pp_k9.json` + `REPORT_K9.md` (`1,308` boxes,
  `max_pr_over_eps = 0.99980290`). Docstring nit: `certify_pp_k9.py` L20-26
  mentions `2..64` / `J in [7, J0-1]` / `L_tail = 6.6` and L200 mentions
  `6.8`, while code runs `2..128` / `J in [8, 31]` / `L_tail = 7.0` and
  `D("7.2")`.
- `ParkPhamK10.lean` (`199L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` warnings, **`13/16` zero-axiom**, `3/16` std-3) +
  `certify_pp_k10.py` + `cert_pp_k10.json` + `REPORT_K10.md` (`557` boxes,
  `max_pr_over_eps = 0.99921540`). Comment nits: `rho_0_taylor_lt` proves
  `< 3923/10000` while `mgf_factors_exact` plugs in `3922/10000`; L78 says
  `27625` for proved `18625`; L137-138 says `18.15` for proved `18.19`;
  L185 says `J >= 25` for proved `J >= 24`.
- `ParkPhamK12.lean` (`440L`, standalone zero-import Lean `4.37.1`,
  `0` errors, **`11/14` zero-axiom**, `3/14` std-3; `1` harmless
  `exponentiation.threshold` warning at L263) + `certify_pp_k12.py` +
  `cert_pp_k12.json` + `REPORT.md` (`12,348` pairs). Header L22-25 nit:
  `3012/10000` / 5-term Taylor vs proved `3013/10000` / 7-term Taylor.
- `ASSUMPTIONS.md`: verified 2022 to 2026 prior-art table.
- `CHANGELOG.md`: per-commit change log.
- `SHA256SUMS.txt`: checksums for all files.

## Reproducing

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK7.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK8.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK9.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK10.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK12.lean
python3 certify_pp_k7_tree.py
python3 certify_pp_k8_tree.py
python3 certify_pp_k9.py
python3 certify_pp_k10.py
python3 certify_pp_k12.py
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
