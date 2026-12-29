# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 12`

Author: `@staccoverflow`

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 12 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 12`** (**`4.000x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`).
- Natural log equivalent: **`K_ln <= 17.3124`** (`12 / ln 2 <= 17.312340490`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2306.13556`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Headline Update: `K = 48 -> K = 12 -> K = 10` (`4.800x` vs Bell 2023)

Using **per-level dyadic budgets** (`M_0..M_8` + geometric tail for `j >= 9`,
`sum = 0.5`) and a **per-level Geometric MGF** (`L_tail = 7.2, theta = 1.7,
C_prod <= 18.075069728, x_slack >= 0.08261245`), the constant is tightened
further to **`K <= 10`** (`K_ln <= 14.4270`) for ALL `l >= 1` and ALL
`eps in (0, 1)` (**`4.800x` reduction** vs Bell E-JC 2023 Thm 3 `K = 48`).
See `REPORT_K10.md`, `certify_pp_k10.py` (zero-`float`, `557` certified
boxes: `373` exact `l=2..64` + `184` `J=7..22`, `max_pr_over_eps = 0.99921540`),
and `cert_pp_k10.json`.

## Contents

- `ParkPhamK10.lean` (`199L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): formalizes
  all core per-level Geometric-MGF, doubly-exponential tail, and `J >= 24`
  threshold pillars of `K = 10` (`16/16` theorems std-3 or fewer; **`13/16`
  depend on ZERO axioms**; `geomSeries_telescope`, `geomSeries_mul_le`, and
  `J0_tail_all_J_ge_24` use std-3). Comment nits: `rho_0_taylor_lt` proves
  `< 3923/10000` (while `mgf_factors_exact` plugs in `3922/10000`, certified
  in `certify_pp_k10.py`); L78 says `27625` for proved `18625`; L137-138 says
  `18.15` for proved `18.19`; L185 says `J >= 25` for proved `J >= 24`.
- `ParkPhamK12.lean` (`440L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` `sorry`, `0` `native_decide`; `1` harmless
  `exponentiation.threshold` warning on `2000^(8*199)` at L263): formalizes
  all core combinatorial, binomial, Taylor, MGF, and `I >= 199` tail pillars
  (`14/14` theorems std-3 or fewer; **`11/14` depend on ZERO axioms**;
  `prop4_prod_bound`, `mgf_tail_all_I_ge_199`, and `mgf_binom_nat_scaled`
  use std-3). Header L22-25 nit: comment says `3012/10000` / 5-term Taylor
  while theorems prove `3013/10000` / 7-term Taylor (`t0..t7`).
- `certify_pp_k12.py`: zero-dependency, **zero-`float`** Python stdlib `decimal`
  certificate (60-digit precision, explicit `ROUND_FLOOR` / `ROUND_CEILING`
  directed rounding, `~4s` runtime) verifying all cases (`l = 1`, `I = 2`
  with exact `S_2(l <= 3, L = 6) <= C(3,2)/36 + C(3,3)/216 = 19/216`,
  `3 <= I <= 198` exact binomial CDF over `12,348` pairs with
  `min_eps_over_pr_ratio = 1.15951015` at `(I=3, s_max=2)`, and 1-line MGF
  `lambda = 2` tail for all `I >= 199`).
- `cert_pp_k12.json`: certified output JSON (`ok: true`, `float_free: true`).
- `REPORT.md`: complete proof of the 3 exact sharpenings of Bell (2023, Theorem 3).
- `ASSUMPTIONS.md`: verified 2022 to 2026 prior-art table.
- `SHA256SUMS.txt`: checksums for all files.

## Reproducing

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK10.lean
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false ParkPhamK12.lean
python3 certify_pp_k12.py
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
