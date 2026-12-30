# K = 12 by a uniform retry bound

The hypotheses, product sampling argument and singleton case are in
[ASSUMPTIONS.md](ASSUMPTIONS.md). The conclusion here is
`Pr[∃ S ∈ H, S ⊆ X_p] > 1 − eps` for
`p ≥ min(1, 12 q log₂(l/eps))`. The natural-log coefficient is at most
**17.3124**. The Python and Lean checks certify the numerical conditions
below. The reduction to these conditions is a paper argument.

## Rank and budget

For `l ≥ 2` let `s = floor(log₂ l) ≥ 1`, `x = log₂(1/eps) > 0`,
`B = 12 (s + x)`, `I = max(2, floor(B/(15/2)))` and `L = B/I`.
Then `I L ≤ 12 log₂(l/eps)`. At most `s + 1` accepted steps suffice,
including the singleton hit. Take `M(r) = E(r,L)/rho` for ranks `r ≥ 2`,
allowing retries at unchanged rank. This gives a conditional failure
probability at most `rho` for each non-singleton trial. The singleton
and cumulative budget checks below use the same bound.

On a successful halving path each term of size `t` can be charged at
most once. Indeed `floor(r/2) < t ≤ r` implies all later ranks are
smaller than `t`, and also `r ≤ 2t − 1`. Summing the resulting bounds,

```
Σ E(r,L) ≤ S₂(L) = Σ_{t≥2} binom(2t−1,t)/L^t
                 = ((1 − 4/L)^(−1/2) − 1)/2 − 1/L    (L > 4).
```

The identity follows from the binomial series and
`binom(2t−1,t) = binom(2t,t)/2` for `t ≥ 1`. Each term decreases in `L`.

## Two rounds

`I = 2` is equivalent to `s + x < 15/8`, hence to `s = 1` and
`0 < x < 7/8`. Here `l ∈ {2,3}` and `L ≥ 6`. With `m₀ = 1/5`
and `rho = 3013/10000`, the non-singleton loss is at most
`3/36 + 1/216 = 19/216 < (1/2 − m₀) rho`. The degree-seven Taylor
polynomial of `exp(6/5)` exceeds `1/rho`, giving the singleton bound.
The chance of fewer than two successes is at most

```
1 − (1 − rho)^2 = 51181831/100000000 < 5452/10000 < 2^(−7/8) < eps.
```

The second comparison uses eighth powers. One interval suffices.

## Three or more rounds

For `I ≥ 3`, the floor condition is exactly
`5I/8 ≤ s + x < 5(I+1)/8`, with `x > 0`. The converse follows by
multiplying by `8/5` and taking floors. In particular `L ≥ 15/2`.
Choose `m₀ = 164/1000` and `rho = 294/1000`. Squaring positive numbers
gives `sqrt(15/7) < 1464/1000`, whence
`S₂(15/2) < 296/3000 < (1/2 − m₀) rho`. The degree-five Taylor
polynomial of `exp(123/100)` exceeds `1/rho`. Thus the allocated
non-singleton budgets sum to at most `1/2 − m₀` and every trial has
conditional success probability at least `706/1000`.

Count future trials as successes after finishing. Given the history,
couple each success with a fresh uniform variable below its conditional
success probability, then sample the rest of the step conditional on
that outcome. Each uniform below `706/1000` forces a success. This
bounds the probability of missing the deadline by `Pr[Y ≤ s]` for
`Y ~ Bin(I, 706/1000)`, even when ranks depend on previous trials.

### Finite domain

For each `3 ≤ I ≤ 198`, take every `1 ≤ s ≤ floor(5(I+1)/8)`.
Define `z = 5(I+1) − 8s`. The legal interval for `x` is
`[5I/8 − s, z/8) ∩ (0,∞)`. It is empty exactly when `z = 0`, which
occurs at `(I,s) = (8k−1,5k)` for `k = 1,…,24`. The integer inequality

```
A = Σ_{j=0}^s binom(I,j) 706^j 294^(I−j)
A^8 2^z < 1000^(8I)
```

holds for **all 12,348 pairs**, including these 24 empty cases. Hence
for the 12,324 nonempty cells, `Pr[Y ≤ s] < 2^(−z/8) < eps`.
Every integer rank with that `s` lies in `[2^s, 2^(s+1)−1]`.

### Infinite domain

For `I ≥ 199`, apply Markov's inequality to `2^(−Y)` to obtain
`Pr[Y ≤ s] ≤ 2^s (1294/2000)^I`. The exact base comparison
`32 (32 (1294/2000)^8)^199 < 1` and step `32 (1294/2000)^8 < 1`
give `2^(5(I+1)/8) (1294/2000)^I < 1` throughout. Since
`s + x < 5(I+1)/8`, the required strict bound follows.

## Replay and margins

[certify_pp_k12.py](certify_pp_k12.py) emits [the full ledger](cert_pp_k12.json)
on stdout. Each row of `rows_I_ratio8_hi_scaled` pairs `I` with the
list indexed by `s` starting at 1. The entries are the ceilings of
`10^12 A^8 2^z / 1000^(8I)`. Among nonempty cells the largest ceiling
is **498056467434** at **(3,2)**. Decisions use unrounded integers.
For log conversion the first six terms of the positive `2 atanh(1/3)`
series, with the next term times `9/8` bounding the remainder, enclose
`ln 2` between `693147/10^6` and `7/10`.

[ci/replay_k12.py](ci/replay_k12.py) independently convolves integer
Bernoulli masses, checks total mass at each round, rechecks the rates
and tail, and compares every ledger byte. For `0 ≤ x ≤ 1`, the degree-12
exponential polynomial has remainder at most `(14/13)/13!`. For the
negative singleton arguments the degree-12 polynomial is an upper
bound by Taylor's theorem. Neither Python entry point writes files.

[ParkPhamK12Finite.lean](ParkPhamK12Finite.lean) proves
`ParkPhamK12.finite_cdf` for the same full finite range by a kernel
computation linked to the recursive `binomSum`. It recomputes the exact
integer tests independently of JSON. [ParkPhamK12.lean](ParkPhamK12.lean)
checks the rate arithmetic and proves `mgf_binom_nat_scaled` and
`mgf_tail_all_I_ge_199`. The analytic interpretation of these
inequalities remains in the argument above.
