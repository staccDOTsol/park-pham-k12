# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 9`

Author: `@staccoverflow`
Date: 2026-12-29

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 9 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 9`** (**`5.333x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`; improves our own `K = 12 -> 10` to `K = 9`).
- Natural log equivalent: **`K_ln <= 12.9843`** (`9 / ln 2 <= 12.984255368`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2303.02144`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Zero-Gap Certification Summary (`cert_pp_k9.json`)

Verified by [certify_pp_k9.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_park_pham/certify_pp_k9.py)
using Python stdlib `decimal` at 60-digit precision with explicit directed
rounding (`ROUND_FLOOR` / `ROUND_CEILING`), **zero IEEE-754 `float` anywhere**
(`82.11s`, `ok: true`, `float_free: true`):

- **Case 0 (`l = 1`, all `eps in (0, 1)`):** singletons with `|H| > 1/(2q)` give
  `Pr[fail] <= exp(-9 * log2(1/eps) / 2) = eps^(4.5 / ln 2) < eps` (`4.5 / ln 2 >= 6.49212768`).
- **Case 1 (`2 <= l <= 128`, all `eps in (0, 1)`):** exact deterministic halving
  path `l -> floor(l/2) -> ... -> 1 -> 0` and exact `log2(l)` (`706` certified boxes:
  `380` for `2..64` + `326` for `65..128`, `max_pr_over_eps = 0.99973287 < 1.0`),
  with per-level Geometric MGF closing all `x >= x_tail(l)`.
- **Case 2 (`J = ceil(log2 l) in [8, 31]`, all `l in [129, 2^31]`, all `eps in (0, 1)`):**
  - Subcase A (`l in [2^(J-1)+1, 2^J - 1]`): `floor(log2 l) = J - 1`, so any halving
    path visits level `0`, level `J`, and `J - 2` other levels from `{1..J-1}`
    (skipping at least one level `j* in {1..J-1}`). Dropping the smallest `rho_j`
    in `rhos[1:-1]` is strictly conservative and gives exactly `J` levels.
    `J = 8..12` are split into sub-blocks for tight `log2(l_min)`.
  - Subcase B (`l = 2^J`): exact `log2(l) = J` and `J + 1` levels.
  - All `602` boxes in Case 2 pass (`1,308` boxes total, `max_pr_over_eps = 0.99980290 < 1.0`
    at `J=8a_222, x in [0, 1.146842]`).
- **Case 3 (`J >= 32`, all `l > 2^31`, all `eps in (0, 1)`):**
  1-line per-level Geometric MGF tail with `L_tail = 7.0`, `theta = 1.8`,
  balanced budgets `M_0..M_8` + geometric tail `M_j = 0.001 * 2^{-(j-8)}` (`sum = 0.500`),
  `C_prod <= 28.145395111` (`log2 C_prod <= 4.81482699`), `x_slack >= 0.10646470 > 0`,
  `J_0 = 31.3726 < 32`, and exact `E_exact_hi` for all `j <= 6` (`l_i <= 64`)
  with the universal `4^t / 2` bound for all `j >= 7`.

## Note on `K = 8` Exploration

We also tested `K = 8` (`6.000x`): `exact l = 2..128` passed (`1,135` boxes),
and the MGF tail passed (`J_0 = 52` at `L_tail = 6.6, theta = 1.8`), but the
intermediate dyadic block `J = 8..12` hit `pr / eps = 1.33..1.78` at `x = 3.0`
under our current `drop_min` dyadic bound. Thus `K = 9` is our cleanest certified
integer bound across ALL `l >= 1, eps in (0, 1)`.
