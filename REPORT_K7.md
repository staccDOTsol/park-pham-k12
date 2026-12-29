# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 7`

Author: `@staccoverflow`
Date: 2026-12-29

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 7 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 7`** (**`6.857x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`; improves our own `K = 12 -> 10 -> 9 -> 8`
  to **`K = 7`**).
- Natural log equivalent: **`K_ln <= 10.0989`** (`7 / ln 2 <= 10.098865286`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2306.13556`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Zero-Gap Certification Summary (`cert_pp_k7_tree.json`)

Verified end-to-end by [certify_pp_k7_tree.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_park_pham/certify_pp_k7_tree.py)
using Python stdlib `decimal` at 60-digit precision with explicit directed
rounding (`ROUND_FLOOR` / `ROUND_CEILING`), **zero IEEE-754 `float` anywhere**
(`1345.91s`, `ok: true`, `float_free: true`, **`6,630` certified boxes**,
`max_pr_over_eps = 0.99996783 < 1.0`):

- **Case 0 (`l = 1`, all `eps in (0, 1)`):** `exp(-7 * log2(1/eps) / 2) = eps^(3.5 / ln 2) < eps`
  (`3.5 / ln 2 >= 5.0494`).
- **Case 1 (`2 <= l <= 265`, all `eps in (0, 1)`):** exact deterministic halving
  path + exact `log2(l)` (`5,812` boxes; `5,660` for `2..256` with
  `max_pr_over_eps = 0.99988727`).
- **Case 2 (`J = ceil(log2 l) in [9, 42]`, all `l in [266, 2^42]`, all `eps in (0, 1)`):**
  Halving-Tree exact legal-path survival-CDF / MGF DP over `s in {0..64}`
  (exact `max_{l in [2^(j-1)+1, 2^j]} E(l, L)` for `j in {7, 8}` when `J <= 11`,
  universal `4^t / 2` bound for `j >= 9`), adaptive `m_hi in {0.0005, 0.002, 0.01, 0.025}`,
  and exact level split at `J = 9`:
  - `J = 9a` (`l in [266, 511]`, `nlev = 9`): `78` boxes (`max_pr_over_eps = 0.99996783` at `[2.501339, 2.527126]`).
  - `J = 9b` (`l = 512`, `nlev = 10`): `31` boxes (`max_pr_over_eps = 0.99792295`).
  - `J = 10..42` (`l in [513, 2^42]`): `709` boxes (`J = 42` in `1` box, `0.13619965`).
  - Total Case 2: **`818` boxes**.
- **Case 3 (`J >= 43`, all `l > 2^42`, all `eps in (0, 1)`):**
  1-line halving-tree MGF tail (`L_tail = 5.8, theta = 1.8, m0 = 0.14, m_hi = 0.004`,
  `S64 <= 0.5836374398`, `C_prod <= 26.295760777`, `log2 C_prod <= 4.71675833`,
  `x_slack >= 0.02764696 > 0`, **`J_0 = 42.3841373 < 43`**).

## Standalone Lean `4.37.1` Core Formalization (`ParkPhamK7.lean`)

[ParkPhamK7.lean](file:///Users/stacc/.gemini/antigravity/scratch/helium_park_pham/ParkPhamK7.lean)
(`127L`, `4,612B`, `0` imports, `0` errors, **`0` warnings**, `0` `sorry`,
`0` `native_decide`): **`9/10` theorems depend on ZERO axioms** (including
`budget_split_exact`, `geom_tail_ratio_ok` `4 * 20^32 <= 29^32`,
`rho_0_taylor_terms_lb`, `rho_0_taylor_lt`, `x_slack_positive_exact`,
`log2_18_gt_11_13`, `x_slack_rational_exact` `8/319`, `C_prod_log2_lt_19_4`,
and `halving_tree_dp_sound`); **`1/10` std-3** (`J0_tail_all_J_ge_43`,
proving `264 * J >= 11255` for all `J >= 43`).
