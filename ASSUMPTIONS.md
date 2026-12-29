# Assumptions and Prior Art: Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate

Author: `@staccoverflow`
Date: 2026-12-29

## Problem Statement

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. We seek the smallest
rigorously certified universal constant `K` such that whenever

`p >= min(1, K * q * log2(l / eps))`

a `p`-biased random subset `X_p subseteq X` satisfies

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

(Note: if `K * q * log2(l / eps) >= 1`, then `p = 1` and `X_1 = X` succeeds with
probability `1 > 1 - eps`, assuming `H` is nonempty, which holds since `H` is
not `q`-small.)

## Verified Prior Art (2022 to 2026)

| Year | Authors | Reference | Regime | Explicit Constant (`log2`) |
| --- | --- | --- | --- | --- |
| 2022/2024 | Park, Pham | Annals of Math (`arXiv:2203.17207`) | `eps = 1/2` | Unspecified universal `K` (`O(q(log l + eps^{-c}))` for general `eps`) |
| 2023 | Bell | E-JC (`arXiv:2210.03691v2`, Theorem 3) | **All `l >= 2, eps in (0, 1)`** | **`K = 48`** (`L = 8, I = 6 floor(log2(l/eps))`) |
| 2023 | Bell | E-JC (`arXiv:2210.03691v2`, Theorem 2) | `eps = 1/2` only | `K = 8` (`p_c <= 8 q log2(2l)`) |
| 2024 | Tran, Vu | E-JC (`arXiv:2306.13556`) | `eps = 1/2` only | `K = 3.998` (`p_c <= 3.998 q log2(l)`) |

Notes:
- For fixed `eps = 1/2`, Tran and Vu (2024) already achieved `K = 3.998` (better than Bell's `8`). We do NOT claim a record at `eps = 1/2`.
- For the **full optimal-convergence-rate theorem** (all `l >= 1`, all `eps in (0, 1)`, `p >= K * q * log2(l / eps)`), Bell (2023, Theorem 3) gives **`K = 48`**.
- Our sharpening reduces Bell's `K = 48` down to **`K = 12`** (a **`4.000x` reduction**, and `12 / ln 2 <= 17.3124` in natural log), using adaptive zero-`floor`-loss `L = B / I >= 7.5`!

## Exact Source Audited

- Local copy: `/Users/stacc/.gemini/antigravity/scratch/helium_park_pham/paper.html` (`arXiv:2210.03691v2`, May 5, 2023).
- Logarithm convention: **base 2** (`log = log2`).

## Three Exact Sharpenings of Bell (2023, Theorem 3)

1. **Remove the `t = 1` term from the Markov budget via exact singletons.**
   In Bell's halving iteration, reserve a budget `m_0 = 0.164` strictly for the
   final singleton level `l_i = 1`, leaving `rem = 0.5 - m_0 = 0.336` for all
   levels `l_i >= 2`. Because every set added to `U` at levels `l_i >= 2` has
   size `t >= 2`, the total expected weight across all levels `l_i >= 2` is
   strictly bounded by:
   `S_2(L) = sum_{t=2}^inf L^{-t} * binom(2t - 1, t) = (1/2) * (1/sqrt(1 - 4/L) - 1) - 1/L`.
   Setting the per-step Markov threshold to `M_i = E_i / rho` yields
   `Pr[fail step i | history] < rho` for all `l_i >= 2`, where `rho = S_2(L) / (0.5 - m_0)`.
   When level `l_i = 1` is reached, `U union H_i` undercovers `H` and
   `sum_{U in U} q^{|U|} <= 0.5 - m_0`, so either `empty in H_i` (already won) or
   `|H_i| > m_0 / q`. Sampling `W_i` of density `L * q` misses all singletons
   in `H_i` with probability at most `(1 - L * q)^{|H_i|} <= exp(-L * m_0) <= rho`.

2. **Adaptive zero-`floor`-loss `L = B / I` with `L_0 = 7.5`.**
   Let `s_max = floor(log2(l)) >= 1`, `x = log2(1 / eps) > 0`, and
   `B = 12 * (s_max + x) <= 12 * log2(l / eps)`. Set `I = max(2, floor(B / 7.5))`
   and `L = B / I`, so `I * L * q = B * q <= p` with zero `floor` loss.
   For `I >= 3`, `L >= 7.5`, so with `m_0 = 0.164` (`rem = 0.336`) we get
   `S_2(7.5) / 0.336 = 0.29342... < 0.294` and `exp(-7.5 * 0.164) = 0.29230... < 0.294`,
   hence `rho <= 0.294` uniformly.
   For `I = 2`, `B < 22.5` forces `s_max = 1` (`l in {2, 3}`), `x < 7/8`, and
   `L >= 6`. Since the hypergraph is `l`-bounded (`l <= 3`), every `l_{i(t)} <= 3`,
   so `S_2(l <= 3, L = 6) <= C(3, 2)/6^2 + C(3, 3)/6^3 = 3/36 + 1/216 = 19/216`.
   With `m_0 = 0.20`, `rho <= 0.3012` and `Pr[fail] <= 0.5117 < 2^{-7/8} = 0.5453 < eps`.

3. **1-line MGF tail (`lambda = 2`) + exact binomial CDF for `I <= 198`.**
   The number of successes in `I` steps stochastically dominates `Bin(I, 1 - rho)`,
   and `s_max + 1` successes guarantee `l_i = 0`.
   By the 1-line MGF `Pr[Bin(I, 1 - rho) <= s_max] <= 2^{s_max} * ((1 + rho)/2)^I`,
   since `1 - log2(1.294) = 0.628162... > 0.625`, for ALL `I >= 199` we have
   `0.625 * (I + 1) <= I * (1 - log2(1.294))`, giving `Pr[fail] < eps` directly.
   For ALL `3 <= I <= 198` and `1 <= s_max <= floor(0.625 * (I + 1))`, we certify
   the exact binomial CDF in 60-digit directed-rounding `Decimal` with zero floats.
