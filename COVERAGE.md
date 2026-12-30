# Coverage proof for the six adaptive tree certificates

The common [sampling argument](ASSUMPTIONS.md) reduces the claim at a given
K to a deadline bound. The [uniform K = 12 proof](REPORT.md) is separate.
Here a failed attempt retries the same rank. Acceptance either finishes or
moves from rank `r ≥ 2` to **any** rank in `0,…,floor(r/2)`. Zero denotes
success. All bounds below hold conditionally on the entire history.

## Integer ranks and continuous x

Write `x = log₂(1/eps) > 0`. This is a bijection with `0 < eps < 1` by
`eps = 2^(−x)`. Rank one follows from `K/2 > ln 2`. For larger ranks
the infinite-rank proof begins at J₀. The exact-depth profile uses
`J = bit_length(l)`, so `2^(J−1) ≤ l < 2^J` and the last finite rank
is `N = 2^(J₀−1) − 1`. The other five use `J = ceil(log₂ l)`, so
`2^(J−1) < l ≤ 2^J` and `N = 2^(J₀−1)`.

| Profile | Individual roots | First grouped ranks | J₀ | Groups | With x endpoint zero | Boxes |
|---|---|---|---:|---:|---:|---:|
| k7_fulltree_exact | 2…79 | 80…127 | 38 | 109 | 0 | 1,392 |
| k7_tree | 2…265 | 266…511 | 43 | 299 | 6 | 3,536 |
| k8_fulltree | 2…64 | 65…127 | 22 | 79 | 4 | 500 |
| k8_tree | 2…128 | 129…255 | 22 | 142 | 4 | 884 |
| k9 | 2…128 | 129…255 | 32 | 152 | 5 | 627 |
| k10 | 2…64 | 65…127 | 23 | 80 | 3 | 287 |

For the next uncovered integer `lo`, each grouped interval ends at
`hi = min(N, 2^d − 1)` with `d = bit_length(lo)`. The next start is
`hi+1`. This gives disjoint coverage through N, ending with
`[2^36,2^37−1]` for exact depth and `[N,N]` for the other profiles.
These finite groups use **floor** log levels. In particular 128 begins a
new level. Every step to a positive child strictly reduces bit length.
Thus any trajectory from an interval with `d = bit_length(hi)` has at
most d positive ranks, including a possible singleton.

In the JSON, `G = 65536`, `log_floor = floor(G log₂ lo)`,
`h = log_floor/G`. A group has a list of
`[a,b,I,m0,mh,ratio_hi]`. Read m0 and mh in ten-thousandths and
ratio_hi in billionths. Each box covers the **whole** closed interval
`[a/G,b/G]`. The left endpoint gives the affordable price

```
L = K (h + a/G) / I,      I L ≤ K log₂(l/eps).
```

At the right endpoint `2^(−b/G) ≤ eps`. Acceptance requires a rigorous
failure upper bound divided by this smaller number to be at most
`ratio_hi/10^9 < 1`. Adjacent boxes share endpoints. The first starts
at zero, and the last ends at `x_end/G`. The infinite-x estimate below
includes that endpoint. If `x_end = 0`, the estimate covers the whole
group and its box list must be empty. Checking zero is harmless even
though eps = 1 is excluded. No interpolation or sampling argument is used.

## Path budget

Write `E_i = Σ_{t>i/2} binom(i,t) L^(−t)` through t = i, `w_i = E_i^α`
for i ≥ 2 and `w_0 = w_1 = 0`. Use α = 29/50 for the four
`k7_fulltree_exact` blocks spanning 80…1023, and α = 1/2 elsewhere,
including both analytic tails. Put

```
D_0 = D_1 = 0
D_i = w_i + max_{0 ≤ n ≤ floor(i/2)} D_n .
```

Induction on i bounds the sum of weights on every legal path from i.
For an individual root use `S = D_lo`. Only the root and integers up
through its half can occur. For grouped finite boxes use
`S = max_{i=0…63} D_i`. Put `rem = 1/2 − m0 − mh > 0`, with mh = 0
at individual roots. Allocate `rem w_i / S` at each low rank i ≥ 2.
The total is at most rem, and Markov gives retry bound `E_i^(1−α) S / rem`.
Upper enclosures of the two factors suffice. The singleton bound is
`exp(−L m0)`. No argument orders ranks by parity or presumes that a
largest child maximizes the loss.

For a grouped box the high levels are `2^j ≤ i < 2^(j+1)` with
`6 ≤ j ≤ d−1`. Each can be charged at most once. Its budget is
`mh / 2^(j−5)`, with sum at most mh. For `L > 4` use

```
H_j = (4/L)^(2^(j−1)+1) / (2 (1 − 4/L)).
```

Indeed `t ≥ 2^(j−1)+1` and `i ≤ 2t−1`, giving
`binom(i,t) ≤ binom(2t−1,t) ≤ 4^t/2`. Summing a geometric series
gives `E_i ≤ H_j`, so the high retry bound is H_j divided by its budget.

For the four groups with α = 29/50, replace H_j through j = 8
by the maximum of E_i over all ranks in the level. Only the initial
level of 80…127 starts at 80. From higher roots, rank 64 is a legal
descendant, so the maximum for level 6 covers 64…127. Level 9
still uses H_9. These choices are sufficient witnesses for this
partition and imply no optimality.

## Adaptive deadline

Let A_i(t) bound the probability of failing to finish in t more attempts
from rank i. Set A_0(t) = 0, A_i(0) = 1 for i > 0. For each remaining
time separately take `B_i(t) = max_{0 ≤ n ≤ floor(i/2)} A_n(t)`,
including B_1(t) = 0. For retry upper bound r compute

```
A_i(t+1) = r A_i(t) + (1−r) B_i(t).
```

Every B is nonincreasing in t by induction on rank. Starting with
`A_i(0) ≥ B_i(0)`, the mixture lies between its inputs, so A is
nonincreasing and `A_i(t+1) ≥ B_i(t) ≥ B_i(t+1)`. Rounding upward
on a common grid preserves this sandwich. In particular replacing
the actual conditional retry probability by r increases the bound.
Induction on remaining time now proves it for arbitrary history-dependent
child choices. An immediate finish contributes zero.

For grouped roots first form the **entire vector**
`max_{0≤i≤63} A_i(t)` over remaining times. Then, in ascending order
of j, apply the same recurrence with the previous vector as B and the
high retry bound for that j. Every skipped level only removes a delay,
since each new vector dominates its input pointwise. This places the
high attempts before the lower decisions in chronological order.
No maximum is moved past an average.

[Adaptive.lean](Adaptive.lean) proves the two level conventions, path depth
and `ParkPham.adaptive_bound` for finite equiprobable outcomes and tables
satisfying the displayed comparison conditions. The real-probability
conditioning argument above applies directly to arbitrary product measures.

## Exponential bound and both infinite domains

For θ > 1 and θr < 1 set `f(r) = (1−r)/(1−θr)`, increasing and at least
one. At rank i let P_i be the maximum product of these factors over
legal continuations, including i. Then P_i dominates each child's product
times f(r). For a path with at most d more positive ranks, failure after
t attempts is bounded by `θ^(d−t) P_i`. At t = 0 this is at least one.
For the induction, a retry retains d and P_i, while progress leaves at
most d−1 ranks and product at most `P_i/f(r)`. The worst mixture
uses r and its multiplier relative to the claimed next bound is
`θr + (1−r)/f(r) = 1`. This justifies the product even when the next
rank depends on the waiting time. It requires no independence of the
chosen path and the waits.

| Row | L | θ | m0 | mh | Product upper | Cap | v < log₂ θ | u > log₂ cap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 5.8 | 1.8 | .140 | .004 | 26.298257548 | 26.30 | 11/13 | 19/4 |
| 8 | 5.9 | 1.7 | .140 | .002 | 9.406649350 | 9.41 | 13/17 | 13/4 |
| 9 | 7 | 1.8 | .112 | .001 | 28.145395112 | 28.33 | 11/13 | 29/6 |
| 10 | 7.2 | 1.7 | .130 | .001 | 17.998718837 | 18.19 | 19/25 | 21/5 |
| Shared x tail | 7.5 | 2.6 | .190 | .002 | 7.979966617 | 7.99 | 11/8 | 3 |

The product calculation uses **upper-inclusive** levels
`2^j < i ≤ 2^(j+1)`. The same H_j remains valid. Rows 7, 8 and the
shared row use the low path budget and product maxima through 64, then
H_j starting at j = 6. Rows 9 and 10 charge all levels j = 0…7, with
budgets in thousandths respectively `[55,149,98,54,20,8,2,1]` and
`[45,125,95,60,32,8,3,1]`. They maximize E_i over every integer of
each level through 64, then use H_6 and H_7. Their geometric reserves
start at j = 8. Every row charges the singleton once, conservatively
even if skipped.

Starting at j = s, the remaining budgets halve from mh/2. Successive
retry envelopes have ratio `2 (4/L)^(2^(j−1)) ≤ 1/2`, checked at s.
Their sum is at most twice the first rate r*. Every finite product
of denominators is at least `1 − Σ θr ≥ 1 − 2θr* > 0` by induction.
Numerators are at most one. Thus the tail multiplier is bounded by
`1/(1 − 2θr*)` uniformly in the last visited level.

For a row paid at K' ≤ K put `c = K'/L` and
`I = floor(c(h+x))`. A sufficient test for strict failure below eps is

```
v (c(h+x) − d − 1) ≥ x + u.
```

Indeed `I > c(h+x)−1` so `(I−d) log₂ θ > x + log₂ P_i`. Every row
has positive slope `cv−1`. For each finite group use the first
nonnegative grid point satisfying this test for either its own row or
the shared K'=7 row. The generator takes the smaller of the two rounded-up
thresholds, clipped at zero. Replay checks the inequality there and its
failure one grid point earlier when positive. The shared row's J field
is zero because it is used only within finite groups.

For J ≥ J₀ use only the corresponding K row and `h = J−1`.
For exact depth, `d = J`, including a possible singleton. The test
at x = 0 reduces to `(c−1)J ≥ 1+c+u/v`, or `264 J ≥ 9979` for K = 7.
[ParkPhamK7.lean](ParkPhamK7.lean) checks this for J ≥ 38. This uses
the same product as the other K = 7 profile. Its arithmetic bounds
every legal path regardless of the convention used to count steps.

For the other profiles take `d = J+1`.
The test at x = 0 reduces to `(c−1)J ≥ 2+c+u/v`. Here c > 1.
[Spec.lean](Spec.lean) checks the comparisons by integer powers and
proves the threshold from J₀ onward. In particular the tighter
`18.19^5 < 2^21` gives `133 J ≥ 3049` starting at J = 23 for K = 10.

## Enclosures and replay

[pp_tree.py](pp_tree.py) uses unbounded integers and exact fractions.
All proof comparisons are independent of machine floating point.

* Put `R = 2^96`. Repeated squaring of a normalized rank, flooring
  after each operation, produces a lower bound on the 16-bit binary
  logarithm. The replay brackets the floor independently and handles
  powers of two exactly. For eps, repeated integer square roots starting
  at R/2 bound `2^(−1/2),…,2^(−1/65536)` from below on this scale.
  Multiplying the selected roots downward and shifting by the integral
  part gives a lower endpoint. The positive series for `2 atanh(1/3)`
  truncated at ten terms bounds ln 2 below for the displayed conversions.
* For `z = 1/L`, start from `E_2 = z²`. Pascal expansion gives
  `E_(i+1) = (1+z) E_i + binom(i,i/2) z^(i/2+1)` for even i.
  For odd i the correction is `−binom(i,(i+1)/2) z^((i+1)/2)`.
  The absolute boundary term starts at z for i = 1 and advances by
  multiplying by 2z on entry to even i, or by `2i/(i+1)` on entry
  to odd i. Maintain both lower and upper integers at scale R²,
  subtracting only the lower integer. For high levels compute the
  power in H_j by upward squaring. For α = 1/2 an upper integer e
  for R²E gives `isqrt(e−1)+1` as an upper integer for Rw.
* For α = 29/50, Decimal proposes an integer W. Require W > 1 and
  `(W−1)^50 R^8 < e^29 ≤ W^50 R^8` with exact integers. Then W
  bounds `R (e/R²)^α` above, and `ceil(e/(W−1))` bounds
  `R (e/R²)^(1−α)` above. Both powers are increasing in the loss.
  Replay independently encloses each power by widening ln upward,
  multiplying by the positive exponent upward and widening exp upward.
* For singleton miss probability reciprocate a positive Taylor lower
  sum for `exp(L m0)`, flooring terms at scale R through degree 40
  or the first zero. Omitted terms are nonnegative. Round retry bounds
  up at scale R. Evaluate MGF factors as exact fractions at those
  upper rates, with positive denominators. The finite table uses scale
  `2^(112+floor(a/G))`. With retry numerator r and scaled entries A, B,
  `B − floor((B−A)r/R)` rounds the entire mixture upward in one step.
  Each transition checks B ≤ A. Final ratio and product ceilings use
  integer division at scale one billion.
* The search tries up to three round counts near `K(h+a/G)/6`, then
  can widen to all integers from d through `floor(K(h+a/G)/3)` with
  additional reserves. It skips invalid rates and geometric envelopes
  outside L > 4. These are sufficient witnesses. No optimality or
  impossibility inference follows from this search. Endpoints are
  proposed by binary search, then checked directly. A missing witness,
  nonpositive width, exhausted resource or inconclusive comparison cannot
  yield a successful ledger.

[ci/replay_tree.py](ci/replay_tree.py) recomputes the full partition,
direct binomial sums, path budgets, time-major recurrence and both
tails. It uses 70 significant digits, explicit floor operations for
lower bounds and ceiling for upper bounds. Each correctly rounded
nearest ln, exp or sqrt is widened by the adjacent representable value
in the required direction. All negative exponent arguments use exact
sign reversal. The table uses both coefficients rounded up at a fixed
upper retry rate, avoiding cancellation in `1−CDF`. It requires every
serialized ceiling to agree with its independent upper enclosure.

[Products.lean](Products.lean) independently evaluates all five product
checks with integer scale `10^24`, direct binomial sums, degree-30
Taylor lower sums and upward-rounded products. The kernel checks
the recorded billionths, including that each smaller adjacent numerator
fails for that enclosure. It does not evaluate the finite tree JSON.
[Statements.lean](Statements.lean) locks the public interfaces.
The gate compares every byte with fresh stdout, checks the reviewed
hashes and counts, runs both independent replays on the fresh files and
compares the parameter rows and product caps with compiled Lean values.
