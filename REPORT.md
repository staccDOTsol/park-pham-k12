# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 12`

Author: `@staccoverflow`
Date: 2026-12-29

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 12 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 12`** (**`4.000x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`).
- Natural log equivalent: **`K_ln <= 17.3124`** (`12 / ln 2 <= 17.312340490`).
- Prior-art honesty: for fixed `eps = 1/2`, Tran and Vu (E-JC 2024,
  `arXiv:2306.13556`) already achieved `K = 3.998` (`p_c <= 3.998 q log2 l`).
  Our improvement applies specifically to the **full optimal-convergence-rate
  theorem** for all `l >= 1` and all `eps in (0, 1)`.

## Three Exact Sharpenings of Bell (2023, Theorem 3)

1. **Exact singleton removal (`t = 1`).**
   Reserve a budget `m_0` exclusively for level `l_i = 1`, leaving `0.5 - m_0`
   for all levels `l_i >= 2`. Because every set added to `U` at levels `l_i >= 2`
   has size `t >= 2`, the total expected weight across all `l_i >= 2` is bounded by:
   `S_2(L) = sum_{t=2}^inf L^{-t} binom(2t - 1, t) = (1/2)*(1/sqrt(1 - 4/L) - 1) - 1/L`.
   Setting the per-step Markov threshold to `M_i = E_i / rho` yields
   `Pr[fail step i | history] < rho` for every `l_i >= 2`, where `rho >= S_2(L) / (0.5 - m_0)`.
   When `l_i = 1` is reached, `U union H_i` undercovers `H` with
   `sum_{U in U} q^{|U|} <= 0.5 - m_0`, so either `empty in H_i` (already won) or
   `|H_i| > m_0 / q`. A random subset `W_i` of density `L * q` misses all
   singletons in `H_i` with probability at most `(1 - L * q)^{|H_i|} <= exp(-L * m_0) <= rho`.

2. **Adaptive zero-`floor`-loss `L = B / I` (`L_0 = 7.5`).**
   With `s_max = floor(log2 l) >= 1`, `x = log2(1/eps) > 0`, and
   `B = 12 * (s_max + x) <= 12 * log2(l / eps)`, set `I = max(2, floor(B / 7.5))`
   and `L = B / I`, so `I * L * q = B * q <= p` with zero `floor` loss.
   - If `I = 2`, then `B < 22.5`, forcing `s_max = 1` (`l in {2, 3}`),
     `x < 7/8`, and `L >= 6`. Since `H` is `l`-bounded (`l <= 3`), every
     `l_{i(t)} <= 3`, so `S_2(l <= 3, L = 6) <= C(3,2)/6^2 + C(3,3)/6^3 = 3/36 + 1/216 = 19/216`
     (exact `binom(3, 3) = 1`, not the general `binom(2t - 1, t)` bound). With `m_0 = 0.20`,
     `rho <= 0.30119421`, so `Pr[fail] <= 1 - (1 - rho)^2 = 0.51167047 < 2^{-7/8} = 0.54525386 < eps`.
   - If `I >= 3`, then `L >= 7.5`. With `m_0 = 0.164`, both
     `S_2(7.5) / 0.336 < 0.29342774 < 0.294` and `exp(-7.5 * 0.164) < 0.294`.

3. **1-line MGF tail (`lambda = 2`) + exact binomial CDF.**
   In `I` steps, `s_max + 1` successes guarantee `l_i = 0`, and the number of
   successes stochastically dominates `Bin(I, 1 - rho)`.
   By the 1-line MGF `Pr[Bin(I, 1 - rho) <= s_max] <= 2^{s_max} * ((1 + rho)/2)^I`,
   since `1 - log2(1.294) = 0.62816238 > 0.625`, for ALL `I >= 199` we have
   `0.625 * (I + 1) <= I * (1 - log2(1.294))`, yielding `Pr[fail] < eps`.
   For ALL `3 <= I <= 198` and `1 <= s_max <= floor(0.625 * (I + 1))`
   (`12,348` pairs), [certify_pp_k12.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_park_pham/certify_pp_k12.py)
   verifies `Pr[Bin(I, 1 - rho) <= s_max] < eps` strictly using 60-digit
   directed-rounding `Decimal` with zero IEEE-754 `float` anywhere.

## Edge Case Note (`q`, `|X|`, and `1 - (1 - Lq)^I`)

To apply Bell's Proposition 4 (`W_i` uniform of exact size `L * q * |X_i|`),
note that `1 - (1 - L*q)^I <= I * L * q = B * q <= p`, so the union
`W = union_{i=1}^I W_i` is stochastically dominated by `X_p`. Adding dummy
elements not belonging to any hyperedge in `H` (the standard argument in
Bell 2023, Section 3) ensures `L * q * |X_i|` is an integer with zero loss;
if `L * q >= 1`, then `p >= 12 * q * log2(l/eps) >= 12 * q > 1`, so `p = 1`
and `X_1 = X` succeeds with probability `1 > 1 - eps`.

## Certification Summary (`cert_pp_k12.json`)

| Case | Range | Result |
| --- | --- | --- |
| Case 0 | `l = 1, eps in (0, 1)` | `exp(-6 log2(1/eps)) = eps^(6/ln 2) < eps` (`6/ln 2 >= 8.656`) |
| Subcase 1a | `I = 2` (`l in {2, 3}, x < 7/8`) | `pr_fail_hi = 0.51167047 < 0.54525386 = eps_min_lo` |
| Subcase 1b finite | `3 <= I <= 198, 1 <= s_max <= floor(0.625*(I+1))` | `12,348/12,348` pairs PASS (zero `float`, `4.37s`) |
| Subcase 1b tail | `I >= 199` (all `l >= 2, eps in (0, 1)`) | `rate_lo = 0.62816238 > 0.625` (`diff_lo = 0.00316238`) |
