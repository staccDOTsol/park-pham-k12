# Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate: `K = 48 -> K = 10`

Author: `@staccoverflow`
Date: 2026-12-29

## Theorem

Let `H` be an `l`-bounded hypergraph (`l >= 1`) on a finite set `X` that is not
`q`-small (`q in (0, 1)`), and let `eps in (0, 1)`. If

`p >= min(1, 10 * q * log2(l / eps))`,

then

`Pr[exists S in H such that S subseteq X_p] > 1 - eps`.

- Base-2 log constant: **`K <= 10`** (**`4.800x` reduction** vs T. Bell, E-JC 2023,
  `arXiv:2210.03691v2` Theorem 3, `K = 48`; improves our own `K = 12` by a further
  `2` units).
- Natural log equivalent: **`K_ln <= 14.4270`** (`10 / ln 2 <= 14.426950408`).
- Prior-art honesty: for fixed `eps = 1/2` only, Tran and Vu (E-JC 2024,
  `arXiv:2306.13556`) give `K = 3.998` (`p_c <= 3.998 q log2 l`). Our bound
  tightens the **full optimal-convergence-rate theorem** for all `l >= 1` and
  all `eps in (0, 1)`.

## Key New Proof Ingredient (Per-Level Geometric MGF)

Partition the halving upper bound `l_i` into dyadic levels:
- Level `j = 0`: `l_i = 1` (singletons).
- Level `j >= 1`: `2^{j-1} + 1 <= l_i <= 2^j`.

At each level `j >= 1`, define:
`E_j(L) := max_{l_i in (2^{j-1}, 2^j]} sum_{t = floor(l_i/2)+1}^{l_i} binom(l_i, t) / L^t`.

For `j >= 6`, since every `t >= 2^{j-2} + 1` and `l_i <= 2t - 1`, we have
`binom(l_i, t) <= binom(2t - 1, t) <= 4^t / 2`, giving the uniform 2-line bound:
`E_j(L) <= (1/2) * (4/L)^{2^{j-2} + 1} / (1 - 4/L)`.

Because `E_j(L)` decays **doubly exponentially** in `j`:
1. Assign explicit budgets summing to exactly `0.5`:
   `M_0 = 0.130`, `M_1 = 0.045`, `M_2 = 0.125`, `M_3 = 0.095`, `M_4 = 0.060`,
   `M_5 = 0.032`, `M_6 = 0.008`, `M_7 = 0.003`, `M_8 = 0.001`, and geometric tail
   `M_j = 0.001 * 2^{-(j-8)}` for all `j >= 9` (`sum_{j>=9} M_j = 0.001`).
2. At level `j >= 1`, define failure by `sum_{U in C_i} q^{|U|} > M_j`. By
   Bell's Proposition 4 and Markov's inequality, `Pr[fail | history] < rho_j := E_j(L) / M_j`.
   At level `j = 0` (`l_i = 1`), `U union H_i` undercovers `H` with
   `sum_{U in U} q^{|U|} <= 0.5 - M_0`, so either `empty in H_i` (already won) or
   `|H_i| > M_0 / q`, giving `Pr[fail | history] <= exp(-L * M_0) =: rho_0`.
3. The total number of steps to reach `l_i = 0` is stochastically dominated by
   `T = sum_{j=0}^{s_max} G_j`, where `G_j ~ Geom(1 - rho_j)` are independent
   in `{1, 2, ...}`. Its moment generating function for `theta = 1.7` satisfies:
   `Pr[T > I] <= theta^{s_max + 1 - I} * prod_{j=0}^{s_max} (1 - rho_j) / (1 - theta * rho_j)`.
   For `L >= L_tail = 7.2`, the infinite product is bounded by `C_prod <= 18.075069728`
   (`log2 C_prod <= 4.17592930`), including the rigorously bounded tail
   `prod_{j>=9} <= exp(2 * theta * rho_9)`.
4. For any `l >= 2`, let `J = ceil(log2 l) >= 1` so `2^{J-1} + 1 <= l <= 2^J`.
   Then `l` starts in level `J` and visits at most `J + 1` levels (`J, ..., 0`),
   while `log2(l) >= log2(2^{J-1} + 1) > J - 1`. With `x = log2(1/eps)`:
   - **Case `l = 1`** (all `eps in (0, 1)`): singletons with `|H| > 1/(2q)` give
     `Pr[fail] <= exp(-10 * log2(1/eps) / 2) = eps^{5 / ln 2} < eps`.
   - **Case `l >= 2`, `J >= 23`** (all `x >= 0`): `I = floor(10*(J - 1 + x)/7.2)`
     satisfies the MGF inequality directly (`x_slack = 10/7.2 - 1/log2(1.7) >= 0.08261245 > 0`,
     `J_0 = 22.7412 < 23`).
   - **Case `2 <= l <= 64`**: each exact integer `l` uses its exact halving path
     `l -> floor(l/2) -> ... -> 1 -> 0` and exact `log2(l)` (see `cert_pp_k10.json` for
     exact box count), with the same MGF closing all `x >= x_tail(l)`.
   - **Case `J in [7, 22]`** (all `l in [65, 2^22]`): exact `log2(l) >= log2(2^{J-1} + 1)`
     and at most `J + 1` levels (see `cert_pp_k10.json` for exact box count and
     `max_pr_over_eps`), with the same MGF closing all `x >= x_tail(J)`.
   - All cases verified by zero-`float` 60-digit directed-rounding `Decimal`
     (`cert_pp_k10.json`, `ok: true`, `float_free: true`).

## Soundness Check on Dyadic Levels

Because `E_j(L) = max_{l_i in (2^{j-1}, 2^j]} sum_{t=floor(l_i/2)+1}^{l_i} C(l_i, t) / L^t`
takes the maximum over every integer in level `j`, any halving trajectory starting
at `l <= 2^J` enters each level `j in {0, ..., J}` at most once and exits to a
strictly smaller level on the first success. Therefore `T <= sum_{j=0}^{J} G_j`
with independent `G_j ~ Geom(1 - rho_j)` holds unconditionally. For the exact
`l = 2..64` branch, each `l_cur` on the deterministic halving path is used
directly, so the bound is exact.

*(Note: in `cert_pp_k10.json`, `rhos_0_to_8_hi` is formatted in scientific
notation: `rho_7 <= 1.4127e-6`, `rho_8 <= 2.8737e-14`, and the infinite tail
`j >= 9` satisfies `prod_{j>=9} (1 - rho_j)/(1 - 1.7*rho_j) <= exp(3.4 * rho_9)`.)*
