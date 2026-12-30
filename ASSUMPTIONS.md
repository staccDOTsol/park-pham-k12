# From the Park–Pham process to the numerical bounds

This is the mathematical argument shared by the reports. The finite-set
and probability arguments here are outside the Lean kernel. Each numerical
certificate must supply the budgets, conditional retry bounds and strict
deadline inequality used below. [REPORT.md](REPORT.md) covers the uniform
K = 12 proof. The other reports cover the rank-dependent methods.

## Statement and conventions

Let `X` be a finite set and `H` a family of subsets of `X`, each of size at
most the integer `l ≥ 1`. Duplicate edges do not matter. A cover `A` of `H`
has some `a ∈ A` contained in each edge of `H`. Its weight is
`w(A) = Σ_{a ∈ A} q^|a|`. Assume `0 < q < 1` and that every cover has
weight **strictly greater** than `1/2`. This is the non-q-small hypothesis.
For `0 < eps < 1`, put `x = log₂(1/eps) > 0`. The target is

```
Pr[∃ S ∈ H, S ⊆ X_p] > 1 − eps  whenever
min(1, K q (log₂ l + x)) ≤ p ≤ 1,
```

where `X_p` includes each vertex independently with probability `p`.
This follows the halving strategy of [Bell, Theorem 3](https://arxiv.org/abs/2210.03691v2).
The argument below derives the fragment estimate directly for product sampling.

If `H` were empty the empty cover would work, so `p = 1` always succeeds.
An empty edge also guarantees success. Otherwise take `p < 1`. For `l = 1`,
there are more than `1/(2q)` singletons since `H` covers itself. The miss
probability is at most `exp(−p/(2q)) ≤ exp(−K x/2) < eps` whenever
`K/2 > ln 2`.

## Sampling and the two invariants

For `l ≥ 2`, fix an integer `I ≥ 1` and a price `L > 0` with
`I L ≤ K (log₂ l + x)`. Set `u = L q`, so `0 < u ≤ I u ≤ p < 1`.
Use `I` independent product samples of density `u`, even if the process
finishes early. Their union is a product sample of density
`1 − (1 − u)^I ≤ I u ≤ p`, coupled inside `X_p` by shared per-vertex
uniform random variables. This handles irrational parameters and finite
ground sets directly.

Start with residual family `G = H`, discard family `U = ∅`, and exposed
union `V = ∅`. At all times

1. `U ∪ G` covers `H`.
2. For each `T ∈ G` there is an original edge contained in `V ∪ T`.

Thus an empty residual edge witnesses success. While the accumulated
discard weight is at most `1/2`, the first invariant precludes an empty
residual family. When the residual rank bound is one and
`w(U) ≤ 1/2 − m₀`, absence of the empty edge implies
`q |G| > m₀`. A fresh sample misses all these singletons with conditional
probability at most `exp(−L m₀)`. A hit suffices by the second invariant.

## A step at rank bound r ≥ 2

Condition on the entire history and take the next independent sample `W`.
For each `S ∈ G` choose `T ∈ G` contained in `S ∪ W` minimizing
`|T ∖ W|`, breaking ties by a fixed order. The choice exists since `S`
itself is eligible. Keep the distinct fragments `F = T ∖ W ⊆ S`.
On acceptance, add fragments of size `t > floor(r/2)` to `U` and replace
`G` by the other fragments. Every old residual contains its chosen
fragment. The chosen parent's original edge lies in `V ∪ W ∪ F`. Both
invariants therefore persist when `V` is enlarged by `W`. On rejection
preserve `G` and `U` and still enlarge `V` by `W`. Retries never charge
the discard budget. Each accepted nonterminal step reduces the rank
bound to at most `floor(r/2)`, including any smaller legal successor.

For a fixed size `t`, encode each pair `(W,F)` by `Z = W ∪ F` and `F`.
This is injective since `W = Z ∖ F`. For any such `Z`, fix the first edge
`R ∈ G` contained in `Z`. Existence follows from `T ⊆ Z`. Since
`Z ⊆ S ∪ W`, minimality gives `|R ∖ W| ≥ |F|`. But `R ∖ W ⊆ F`,
so `F ⊆ R`. Thus at most `binom(r,t)` distinct choices of `F` can occur
for a given `Z`. The product probabilities of the two specific sets satisfy
`Pr[W] / Pr[Z] = ((1 − u)/u)^t`. Summing over `Z` and charging `q^t`
per fragment bounds the conditional expected weight of the large
fragments by

```
E(r,L) = Σ_{floor(r/2) < t ≤ r} binom(r,t) L^(−t).
```

Accept if this random weight is at most the allocated budget `M(r) > 0`.
Markov's inequality bounds the conditional rejection probability by
`E(r,L)/M(r)`. It suffices that the budgets on **every** accepted path
sum to at most `1/2 − m₀`. Conditional bounds hold after arbitrary
histories. A deadline estimate must therefore allow the next rank to
depend on time spent on prior retries.

## Scope of verification

The certificates address these numerical sufficient conditions. The Lean
modules check the arithmetic, inductions and finite comparisons stated
in their declarations. In particular, the fixed-size counting lemmas in
`ParkPhamK12.lean` are independent of the product-sampling proof above.
No claim of a fully formalized hypergraph theorem follows solely from
compiling them.
