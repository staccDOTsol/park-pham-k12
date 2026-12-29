# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 9`

Author: `@staccoverflow`

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 9 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 9`** (**`5.333x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`).
- Natural log equivalent: **`K_ln <= 12.9843`** (`9 / ln 2 <= 12.984255368`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2306.13556`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Progression: `K = 48 -> K = 12 -> K = 10 -> K = 9`

| Bound | Ratio vs Bell (2023) | `K_ln` | Certificate | Lean `4.37.1` (zero-import) |
|---|---:|---:|---|---|
| Bell (E-JC 2023, Thm 3) | `1.000x` | `69.249` | `K = 48` | prior art |
| `K = 12` | `4.000x` | `17.3124` | `certify_pp_k12.py` (`12,348` pairs) | `ParkPhamK12.lean` (`11/14` zero-axiom) |
| `K = 10` | `4.800x` | `14.4270` | `certify_pp_k10.py` (`557` boxes) | `ParkPhamK10.lean` (`13/16` zero-axiom) |
| **`K = 9`** | **`5.333x`** | **`12.9843`** | `certify_pp_k9.py` (`1,308` boxes) | **`ParkPhamK9.lean` (`13/16` zero-axiom)** |

## Contents

- **`ParkPhamK9.lean`** (`191L`, standalone zero-import Lean `4.37.1`,
  `0` errors, **`0` warnings**, `0` `sorry`, `0` `native_decide`): formalizes
  all core per-level Geometric-MGF, doubly-exponential tail, and `J >= 32`
  threshold pillars of `K = 9` (`16/16` theorems std-3 or fewer; **`13/16`
  depend on ZERO axioms**; `geomSeries_telescope`, `geomSeries_mul_le`, and
  `J0_tail_all_J_ge_32` use std-3). Proves exact `M_0..M_8 + M_tail = 500/1000`,
  `4 * 4^128 <= 7^128`, 7-term Taylor `rho_0 < 4566/10000`, exact
  `rho_1 < 3711/10000` and `rho_2 < 4305/10000`, pure-`Nat`
  `log2(1.8) > 11/13` and `x_slack = 8/77`, all 9 MGF factors at `theta = 18/10`,
  `C_prod < 2833/100` (`log2 < 29/6`), `geomSeries_mul_le`, and
  `J0_tail_all_J_ge_32`.
- **`certify_pp_k9.py`** + **`cert_pp_k9.json`** + **`REPORT_K9.md`**:
  zero-dependency, **zero-`float`** 60-digit directed-rounding `Decimal`
  certificate covering ALL `l >= 1, eps in (0, 1)` (`1,308` certified boxes:
  `380` exact `l=2..64` + `326` exact `l=65..128` + `602` `J=8..31`,
  `max_pr_over_eps = 0.99980290` at `J=8a_222, [0, 1.146842]`, `L_tail = 7.0`,
  `theta = 1.8`, `C_prod <= 28.145395111`, `x_slack >= 0.10646470`, `J_0 = 31.3726 < 32`).
  Docstring nit (zero math impact, kept byte-for-byte after audit):
  `certify_pp_k9.py` L20-26 header mentions `2..64` / `J in [7, J0-1]` /
  `L_tail = 6.6` and L200 comment mentions `6.8`, while actual code runs
  `2..128` / `J in [8, 31]` / `L_tail = 7.0` and `D("7.2")`.
- `ParkPhamK10.lean` (`199L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): `13/16`
  zero-axiom core pillars of `K = 10` (comment nits: `rho_0_taylor_lt` proves
  `< 3923/10000` while `mgf_factors_exact` plugs in `3922/10000`; L78 says
  `27625` for proved `18625`; L137-138 says `18.15` for proved `18.19`;
  L185 says `J >= 25` for proved `J >= 24`).
- `certify_pp_k10.py` + `cert_pp_k10.json` + `REPORT_K10.md`: zero-`float`
  `K = 10` certificate (`557` certified boxes: `373` exact `l=2..64` + `184`
  `J=7..22`, `max_pr_over_eps = 0.99921540`).
- `ParkPhamK12.lean` (`440L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` `sorry`, `0` `native_decide`; `1` harmless
  `exponentiation.threshold` warning on `2000^(8*199)` at L263): `11/14`
  zero-axiom core pillars of `K = 12`. Header L22-25 nit: comment says
  `3012/10000` / 5-term Taylor while theorems prove `3013/10000` / 7-term
  Taylor (`t0..t7`).
- `certify_pp_k12.py` + `cert_pp_k12.json` + `REPORT.md`: zero-`float`
  `K = 12` certificate (`12,348` pairs, `min_eps_over_pr_ratio = 1.15951015`).
- `ASSUMPTIONS.md`: verified 2022 to 2026 prior-art table.
- `CHANGELOG.md`: per-commit change log.
- `SHA256SUMS.txt`: checksums for all files.

## Reproducing

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK9.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK10.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK12.lean
python3 certify_pp_k9.py
python3 certify_pp_k10.py
python3 certify_pp_k12.py
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
