# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 8`

Author: `@staccoverflow`
Date: 2026-12-29

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 8 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 8`** (**`6.000x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`; improves our own `K = 12 -> 10 -> 9`
  to **`K = 8`**).
- Natural log equivalent: **`K_ln <= 11.5416`** (`8 / ln 2 <= 11.541560327`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2303.02144`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Key Mathematical Upgrade: Halving-Tree Exact Legal-Path DP

Our previous dyadic bound (`K = 9`) bounded each dyadic level
`j in {2..6}` independently by `max_{l_i in [2^(j-1)+1, 2^j]} E(l_i, L)`.
That simultaneously assumes the worst-case odd sizes `l = 3, 5, 9, 17, 33`,
even though `l_{i+1} <= floor(l_i / 2)` makes them **mutually exclusive**:
`floor((2^(j-1) + 1) / 2) = 2^(j-2)` is the *smallest* (best) size in level `j - 1`!

At `L = 6.6`, the worst-case sum `sum sqrt(E(l_k, L))` drops from `0.757796`
(naive dyadic) to **`0.461309`** (true worst legal halving path
`[127, 63, 31, 15, 7, 3]`), a **`1.64x`** reduction in `sum sqrt(E)` (roughly
**`2.7x`** tighter `rho_j`!).

For ANY `l_0 >= 1`:
- Level `l_i = 1` receives fixed budget `m_0` (`rho_0 = exp(-L_lo * m_0)`).
- Every `l_i in [2..64]` receives budget `M(l_i) = rem * sqrt(E(l_i)) / S_64(L_lo)`,
  where `S_64(L_lo) = max_{legal path in [2..64]} sum sqrt(E(l_i))`.
- Every dyadic level `j >= 7` (`l_i >= 65`) receives geometric tail budget
  `M_j = 0.001 * 2^{-(j-7)}`, summing to `0.002`.
- Along ANY legal halving path `l_0 -> l_1 -> ... -> 0`, the total budget sum is
  `<= m_0 + rem + 0.002 = 0.500`.

For the MGF tail we propagate the exact rounded-UP product recurrence
`dp_f[l] = max_{0 <= nxt <= l//2} dp_f[nxt] * f(l)` over `l in {0..64}`.
For finite `J = 8..21` we propagate the exact rounded-DOWN survival CDF
recurrence `F_l(t) = r_l * F_l(t - 1) + (1 - r_l) * min_{0 <= nxt <= l//2} F_nxt(t - 1)`
(sound by stochastic dominance and monotonicity of `F_nxt` in `t`).

## Zero-Gap Certification Summary (`cert_pp_k8_tree.json`)

Verified by [certify_pp_k8_tree.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_park_pham/certify_pp_k8_tree.py)
using Python stdlib `decimal` at 60-digit precision with explicit directed
rounding (`ROUND_FLOOR` / `ROUND_CEILING`), **zero IEEE-754 `float` anywhere**
(`54.25s`, `ok: true`, `float_free: true`):

- **Case 0 (`l = 1`, all `eps in (0, 1)`):** `exp(-8 * log2(1/eps) / 2) = eps^(4 / ln 2) < eps`
  (`4 / ln 2 >= 5.77078`).
- **Case 1 (`2 <= l <= 128`, all `eps in (0, 1)`):** exact halving path + exact
  `log2(l)` (`1,019` boxes, `max_pr_over_eps = 0.99990950` at `l = 5, x in [5.254299, 10.50859]`).
- **Case 2 (`J = ceil(log2 l) in [8, 21]`, all `l in [129, 2^21]`, all `eps in (0, 1)`):**
  halving-tree exact legal-path CDF/MGF DP (`114` boxes total: `14` at `J=8` down
  to `1` at `J=21`, `max_pr_over_eps = 0.99989310` at `J = 8`).
- **Case 3 (`J >= 22`, all `l > 2^21`, all `eps in (0, 1)`):**
  1-line halving-tree MGF tail (`L_tail = 5.9, theta = 1.7, m0 = 0.14`,
  `S64 <= 0.5647527477`, `C_prod <= 9.4056914032`, `log2 C_prod <= 3.23353399`,
  `x_slack >= 0.04965576 > 0`, **`J_0 = 21.2956888 < 22`**).

Total certified boxes: **`1,133`** (`max_pr_over_eps = 0.99990950 < 1.0`, `54.25s`).
