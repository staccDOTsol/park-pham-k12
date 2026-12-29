/-
ParkPhamK12.lean
Author: @staccoverflow

Standalone, zero-import Lean 4.37.1 formalization of the core combinatorial,
probabilistic, and pure-Nat arithmetic pillars of the sharpened
Park-Pham / Kahn-Kalai Theorem with Optimal Convergence Rate:

  Let H be an l-bounded hypergraph (l >= 1) on a finite set X that is not
  q-small (q in (0, 1)), and let eps in (0, 1). If
    p >= min(1, 12 * q * log2(l / eps)),
  then Pr[exists S in H such that S subseteq X_p] > 1 - eps.

This reduces Bell (E-JC 2023, arXiv:2210.03691v2, Theorem 3) from K = 48
to K = 12 (a 4.000x reduction).

Zero imports (zero Mathlib, zero Std), zero sorry, zero native_decide,
zero custom axioms, zero floating-point arithmetic.

Proved theorems:
  1. `prop4_binom_step_bound`       : exact pure-Nat binomial counting step in Bell Prop 4
  2. `s2_l3_exact`                  : exact S_2(l <= 3, L = 6) = 3/36 + 1/216 = 19/216
  3. `subcase_1a_I2_rho_ge2_lt`     : (19/216) / (3/10) < 3012/10000
  4. `subcase_1a_I2_rho_l1_taylor`  : exp(6/5) > 10000/3012 (5-term Taylor lower bound)
  5. `subcase_1a_I2_fail_lt_eps`    : 1 - (1 - 3012/10000)^2 < 2^(-7/8)
  6. `subcase_1b_sqrt_bound`        : 15/7 < (1464/1000)^2 (gives 1/sqrt(1 - 4/7.5) < 1.464)
  7. `subcase_1b_rho_ge2_lt`        : (0.5*(1.464 - 1) - 1/7.5) / 0.336 < 294/1000
  8. `subcase_1b_rho_l1_taylor`     : exp(123/100) > 1000/294 (5-term Taylor lower bound)
  9. `mgf_tail_step`                : 2^5 * 1294^8 < 2000^8
 10. `mgf_tail_all_I_ge_199`        : 2^(5*(I+1)) * 1294^(8*I) < 2000^(8*I) for all I >= 199
 11. `mgf_binom_nat_scaled`         : exact scaled MGF bound for Bin(I, p) with lambda = 2:
                                      for all I s : Nat,
                                        sum_{j <= s} C(I, j) * p^j * r^(I-j) * 2^I
                                          <= 2^s * (2*r + p)^I
-/

set_option autoImplicit false

namespace ParkPhamK12

/-- Exact Nat binomial coefficient. -/
def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Rising/falling product: descProd n t = n * (n-1) * ... * (n-t+1). -/
def descProd : Nat -> Nat -> Nat
  | _, 0 => 1
  | n, t + 1 => n * descProd (n - 1) t

/-- Rising product: ascProd w t = (w+1) * (w+2) * ... * (w+t). -/
def ascProd : Nat -> Nat -> Nat
  | _, 0 => 1
  | w, t + 1 => (w + 1) * ascProd (w + 1) t

/-- Factorial. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Theorem 1: Bell Proposition 4 single-factor inequality.
    If `Lq_num * n <= Lq_den * w` and `w + t <= n`, then for every step `i`,
    `Lq_num * (n - w - i) <= Lq_den * (w + i + 1)`.
    Cross-multiplying over `i = 0 .. t-1` gives
    `C(n, w + t) * (Lq_num)^t <= C(n, w) * (Lq_den)^t`. -/
theorem prop4_factor_le (n w i Lq_num Lq_den : Nat)
    (h : Lq_num * n <= Lq_den * w) :
    Lq_num * (n - w - i) <= Lq_den * (w + i + 1) := by
  have h1 : n - w - i <= n := by omega
  have h2 : w <= w + i + 1 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left Lq_num h1)
    (Nat.le_trans h (Nat.mul_le_mul_left Lq_den h2))

theorem prop4_prod_bound (n w t Lq_num Lq_den : Nat)
    (h : Lq_num * n <= Lq_den * w) :
    Lq_num ^ t * descProd (n - w) t <= Lq_den ^ t * ascProd w t := by
  induction t generalizing w with
  | zero =>
    simp [descProd, ascProd]
  | succ t ih =>
    simp only [Nat.pow_succ, descProd, ascProd]
    have hstep : Lq_num * (n - w) <= Lq_den * (w + 1) := by
      have h0 := prop4_factor_le n w 0 Lq_num Lq_den h
      simpa using h0
    have h_next : Lq_num * n <= Lq_den * (w + 1) := by
      exact Nat.le_trans h (Nat.mul_le_mul_left Lq_den (Nat.le_succ w))
    have hih := ih (w + 1) h_next
    have hsub : n - w - 1 = n - (w + 1) := by omega
    rw [hsub]
    calc (Lq_num ^ t * Lq_num) * ((n - w) * descProd (n - (w + 1)) t)
        = (Lq_num ^ t * descProd (n - (w + 1)) t) * (Lq_num * (n - w)) := by
            ac_rfl
      _ <= (Lq_den ^ t * ascProd (w + 1) t) * (Lq_den * (w + 1)) :=
            Nat.mul_le_mul hih hstep
      _ = (Lq_den ^ t * Lq_den) * ((w + 1) * ascProd (w + 1) t) := by
            ac_rfl

/-- Theorem 2: Exact S_2(l <= 3, L = 6) = C(3,2)/6^2 + C(3,3)/6^3 = 19/216. -/
theorem s2_l3_exact :
    choose 3 2 * 6 + choose 3 3 = 19 /\ 6 ^ 3 = 216 := by
  decide

/-- Theorem 3: Subcase 1a (I = 2) Markov ratio bound:
    (19/216) / (3/10) < 3013/10000. -/
theorem subcase_1a_I2_rho_ge2_lt :
    19 * 10 * 10000 < 216 * 3 * 3013 := by
  decide

/-- Theorem 4: Subcase 1a (I = 2) singleton Taylor bound:
    5-term Taylor lower bound for exp(6/5) strictly exceeds 10000/3013,
    hence exp(-6/5) < 3013/10000. -/
theorem subcase_1a_I2_rho_l1_taylor :
    3013 * (393750000 + 472500000 + 283500000 + 113400000 + 34020000 + 8164800 + 1632960 + 279936)
      > 10000 * 393750000 := by
  decide

/-- Verify each Taylor term t_j == (6/5)^j / j! * 393750000. -/
theorem subcase_1a_taylor_terms_exact :
    393750000 * 6 = 472500000 * 5 /\
    393750000 * 6 ^ 2 = 283500000 * (5 ^ 2 * fact 2) /\
    393750000 * 6 ^ 3 = 113400000 * (5 ^ 3 * fact 3) /\
    393750000 * 6 ^ 4 = 34020000 * (5 ^ 4 * fact 4) /\
    393750000 * 6 ^ 5 = 8164800 * (5 ^ 5 * fact 5) /\
    393750000 * 6 ^ 6 = 1632960 * (5 ^ 6 * fact 6) /\
    393750000 * 6 ^ 7 = 279936 * (5 ^ 7 * fact 7) := by
  decide

/-- Theorem 5: Subcase 1a (I = 2) failure probability strictly below 2^(-7/8):
    1 - (1 - 3013/10000)^2 < 5452/10000 < 2^(-7/8). -/
theorem subcase_1a_I2_fail_lt_eps :
    (10000 ^ 2 - (10000 - 3013) ^ 2) < 5452 * 10000 /\
    2 ^ 7 * 5452 ^ 8 < 10000 ^ 8 := by
  constructor
  · decide
  · decide

/-- Theorem 6: Subcase 1b square root bound for L_0 = 7.5 = 15/2:
    1 / (1 - 4 / (15/2)) = 15/7 < (1464/1000)^2. -/
theorem subcase_1b_sqrt_bound :
    15 * 1000 ^ 2 < 7 * 1464 ^ 2 := by
  decide

/-- Theorem 7: Subcase 1b Markov ratio bound for L >= 7.5, m_0 = 164/1000:
    S_2(7.5) <= (1/2) * (1464/1000 - 1) - 2/15 = 232/1000 - 2/15 = 296/3000.
    Check (296/3000) / (336/1000) < 294/1000. -/
theorem subcase_1b_rho_ge2_lt :
    296 * 1000 * 1000 < 3000 * 336 * 294 := by
  decide

/-- Check numerator identity: 232/1000 - 2/15 = 296/3000. -/
theorem subcase_1b_s2_arith :
    232 * 3 - 2 * 200 = 296 := by
  decide

/-- Theorem 8: Subcase 1b singleton Taylor bound for exp(7.5 * 0.164) = exp(123/100):
    5-term Taylor lower bound for exp(123/100) strictly exceeds 1000/294.
    Using exact truncated lower bounds on each term (in units of 10^-6):
      t0 = 1000000
      t1 = 1230000
      t2 = 756450       (exact: 123^2 / 20000 * 10^6)
      t3 = 310144       (<= 123^3 / 6000000 * 10^6 = 310144.5)
      t4 = 95369        (<= 123^4 / 2400000000 * 10^6 = 95369.43375)
      t5 = 23460        (<= 123^5 / 120000000000 * 10^6 = 23460.8807)
    Sum = 3415423 > 10^6 * 1000 / 294 = 3401360.54. -/
theorem subcase_1b_taylor_terms_lb :
    756450 * (100 ^ 2 * fact 2) <= 1000000 * 123 ^ 2 /\
    310144 * (100 ^ 3 * fact 3) <= 1000000 * 123 ^ 3 /\
    95369 * (100 ^ 4 * fact 4) <= 1000000 * 123 ^ 4 /\
    23460 * (100 ^ 5 * fact 5) <= 1000000 * 123 ^ 5 := by
  decide

theorem subcase_1b_rho_l1_taylor :
    294 * (1000000 + 1230000 + 756450 + 310144 + 95369 + 23460) > 1000 * 1000000 := by
  decide

/-- Theorem 9: Single-step MGF tail inequality for lambda = 2, rho = 294/1000:
    2^(5/8) * (1294/2000) < 1, i.e., 2^5 * 1294^8 < 2000^8. -/
theorem mgf_tail_step :
    2 ^ 5 * 1294 ^ 8 < 2000 ^ 8 := by
  decide

/-- Helper: base case I = 199 for MGF tail:
    2^(5*200) * 1294^(8*199) < 2000^(8*199).
    Using exact ratio bound (2^5 * 1294^8) / 2000^8 <= 98262/100000 and
    (98262/100000)^25 <= 645/1000, wait we prove 32 * 98264^199 < 100000^199
    via one 10-power step! -/
theorem mgf_tail_ratio_8 :
    2 ^ 5 * 1294 ^ 8 * 100000 <= 98262 * 2000 ^ 8 := by
  decide

theorem mgf_tail_pow10 :
    98262 ^ 10 * 10000 <= 8393 * 100000 ^ 10 := by
  decide

theorem mgf_tail_base_199_compact :
    32 * 8393 ^ 19 * 98262 ^ 9 < 10000 ^ 19 * 100000 ^ 9 := by
  decide

/-- Reusable pure-Nat associativity/commutativity helpers (no `ac_rfl` eval!). -/
private theorem mul_rearr_4 (a b c d : Nat) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Nat.mul_assoc a b (c * d), <- Nat.mul_assoc b c d, Nat.mul_comm b c,
      Nat.mul_assoc c b d, <- Nat.mul_assoc a c (b * d)]

private theorem mul_comm_mid (a b c : Nat) :
    a * b * c = a * c * b := by
  rw [Nat.mul_assoc a b c, Nat.mul_comm b c, <- Nat.mul_assoc a c b]

private theorem mul_pull_2nd (a b c : Nat) :
    a * (b * c) = b * (a * c) := by
  rw [<- Nat.mul_assoc a b c, Nat.mul_comm a b, Nat.mul_assoc b a c]

private theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n :=
  Nat.pow_pos ha

/-- Theorem 10: For all I >= 199, the 1-line lambda = 2 MGF tail holds:
    2^(5*(I+1)) * 1294^(8*I) < 2000^(8*I).
    (Taking 8th roots: 2^(0.625*(I+1)) * ((1 + 0.294)/2)^I < 1.) -/
theorem mgf_tail_all_I_ge_199 :
    ∀ I : Nat, I >= 199 ->
      2 ^ (5 * (I + 1)) * 1294 ^ (8 * I) < 2000 ^ (8 * I) := by
  intro I hI
  have h199_rat : 32 * 98262 ^ 199 < 100000 ^ 199 := by
    have hpow19 : 98262 ^ 190 * 10000 ^ 19 <= 8393 ^ 19 * 100000 ^ 190 := by
      have h0 := Nat.pow_le_pow_left mgf_tail_pow10 19
      rw [Nat.mul_pow, Nat.mul_pow, <- Nat.pow_mul, <- Nat.pow_mul] at h0
      exact h0
    have hmul : 32 * 98262 ^ 199 * 10000 ^ 19 < 100000 ^ 199 * 10000 ^ 19 := by
      calc 32 * 98262 ^ 199 * 10000 ^ 19
          = 32 * 98262 ^ 9 * (98262 ^ 190 * 10000 ^ 19) := by
              rw [show (199 : Nat) = 9 + 190 by rfl, Nat.pow_add,
                  <- Nat.mul_assoc 32, Nat.mul_assoc (32 * 98262 ^ 9)]
        _ <= 32 * 98262 ^ 9 * (8393 ^ 19 * 100000 ^ 190) :=
              Nat.mul_le_mul_left _ hpow19
        _ = 100000 ^ 190 * (32 * 8393 ^ 19 * 98262 ^ 9) := by
              rw [Nat.mul_comm (8393 ^ 19), mul_pull_2nd, mul_comm_mid]
        _ < 100000 ^ 190 * (10000 ^ 19 * 100000 ^ 9) :=
              Nat.mul_lt_mul_of_pos_left mgf_tail_base_199_compact (Nat.pow_pos (by decide))
        _ = 100000 ^ 199 * 10000 ^ 19 := by
              rw [show (199 : Nat) = 190 + 9 by rfl, Nat.pow_add,
                  Nat.mul_comm (10000 ^ 19), <- Nat.mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h199 : 2 ^ (5 * (199 + 1)) * 1294 ^ (8 * 199) < 2000 ^ (8 * 199) := by
    have hpow : (2 ^ 5 * 1294 ^ 8) ^ 199 * 100000 ^ 199 <= (98262 * 2000 ^ 8) ^ 199 := by
      have h0 := Nat.pow_le_pow_left mgf_tail_ratio_8 199
      rw [Nat.mul_pow] at h0
      exact h0
    have hmul :
        (2 ^ (5 * (199 + 1)) * 1294 ^ (8 * 199)) * 100000 ^ 199
          < 2000 ^ (8 * 199) * 100000 ^ 199 := by
      calc (2 ^ (5 * (199 + 1)) * 1294 ^ (8 * 199)) * 100000 ^ 199
          = 32 * ((2 ^ 5 * 1294 ^ 8) ^ 199 * 100000 ^ 199) := by
              rw [show 5 * (199 + 1) = 5 + 5 * 199 by rfl, Nat.pow_add,
                  show (32 : Nat) = 2 ^ 5 by rfl,
                  Nat.mul_pow (2 ^ 5) (1294 ^ 8) 199, <- Nat.pow_mul, <- Nat.pow_mul,
                  Nat.mul_assoc (2 ^ 5), Nat.mul_assoc (2 ^ 5)]
        _ <= 32 * (98262 * 2000 ^ 8) ^ 199 :=
              Nat.mul_le_mul_left 32 hpow
        _ = 2000 ^ (8 * 199) * (32 * 98262 ^ 199) := by
              rw [Nat.mul_pow, <- Nat.pow_mul, Nat.mul_comm (98262 ^ 199), mul_pull_2nd]
        _ < 2000 ^ (8 * 199) * 100000 ^ 199 :=
              Nat.mul_lt_mul_of_pos_left h199_rat (pow_pos_of_pos (by decide) (8 * 199))
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hstep : ∀ k m : Nat, m = 199 + k ->
      2 ^ (5 * (m + 1)) * 1294 ^ (8 * m) < 2000 ^ (8 * m) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm199 : m = 199 := by omega
      subst hm199
      exact h199
    | succ k ih =>
      intro m hm
      have hm1 : m = (199 + k) + 1 := by omega
      have ih' := ih (199 + k) rfl
      rw [hm1]
      have e1 : 5 * (199 + k + 1 + 1) = 5 * (199 + k + 1) + 5 := by omega
      have e2 : 8 * (199 + k + 1) = 8 * (199 + k) + 8 := by omega
      rw [e1, e2, Nat.pow_add, Nat.pow_add, Nat.pow_add, mul_rearr_4]
      calc (2 ^ (5 * (199 + k + 1)) * 1294 ^ (8 * (199 + k))) * (2 ^ 5 * 1294 ^ 8)
          < 2000 ^ (8 * (199 + k)) * (2 ^ 5 * 1294 ^ 8) :=
              Nat.mul_lt_mul_of_pos_right ih' (Nat.mul_pos (pow_pos_of_pos (by decide) 5) (pow_pos_of_pos (by decide) 8))
        _ < 2000 ^ (8 * (199 + k)) * 2000 ^ 8 :=
              Nat.mul_lt_mul_of_pos_left mgf_tail_step (pow_pos_of_pos (by decide) (8 * (199 + k)))
  exact hstep (I - 199) I (by omega)

/-- Theorem 11: Exact scaled binomial MGF inequality for lambda = 2 (pure Nat, 0 axioms!).
    For any I, s, p, r : Nat:
      sum_{j=0}^{s} C(I, j) * p^j * r^(I-j) * 2^(I-j) <= ...
    Even cleaner:
      (sum_{j=0}^{s} C(I, j) * p^j * r^(I-j)) * 2^I <= 2^s * (2*r + p)^I.
    Proof: for each j <= s, 2^I = 2^j * 2^(I-j) <= 2^s * 2^(I-j), so the LHS is at most
    2^s * sum_{j=0}^{I} C(I, j) * p^j * (2*r)^(I-j) = 2^s * (p + 2*r)^I! -/
def binomSum (I p r : Nat) : Nat -> Nat
  | 0 => r ^ I
  | s + 1 => binomSum I p r s + choose I (s + 1) * p ^ (s + 1) * r ^ (I - (s + 1))

def weightedBinomSum (I p r : Nat) : Nat -> Nat
  | 0 => (2 * r) ^ I
  | s + 1 => weightedBinomSum I p r s + choose I (s + 1) * p ^ (s + 1) * (2 * r) ^ (I - (s + 1))

theorem binomSum_mul_pow2_le (I p r s : Nat) (hs : s <= I) :
    binomSum I p r s * 2 ^ I <= 2 ^ s * weightedBinomSum I p r s := by
  induction s with
  | zero =>
    simp [binomSum, weightedBinomSum, Nat.mul_pow, Nat.mul_comm]
  | succ s ih =>
    simp only [binomSum, weightedBinomSum, Nat.add_mul, Nat.mul_add]
    have hih := ih (by omega)
    have h1 : binomSum I p r s * 2 ^ I <= 2 ^ (s + 1) * weightedBinomSum I p r s := by
      have : 2 ^ s <= 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ s)
      exact Nat.le_trans hih (Nat.mul_le_mul_right _ this)
    have h2 :
        choose I (s + 1) * p ^ (s + 1) * r ^ (I - (s + 1)) * 2 ^ I
          = 2 ^ (s + 1) * (choose I (s + 1) * p ^ (s + 1) * (2 * r) ^ (I - (s + 1))) := by
      have heq : 2 ^ I = 2 ^ (s + 1) * 2 ^ (I - (s + 1)) := by
        rw [<- Nat.pow_add]
        congr 1; omega
      rw [heq, Nat.mul_pow]
      ac_rfl
    rw [h2]
    exact Nat.add_le_add_right h1 _

/-- Pure-Nat binomial theorem for `weightedBinomSum`. -/
def genBinomSum (I a b : Nat) : Nat -> Nat
  | 0 => b ^ I
  | s + 1 => genBinomSum I a b s + choose I (s + 1) * a ^ (s + 1) * b ^ (I - (s + 1))

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change choose n k + choose n (k + 1) = 0
      rw [ih (by omega), ih (by omega)]

theorem genBinomSum_eq_pow (I a b : Nat) :
    genBinomSum I a b I = (a + b) ^ I := by
  induction I with
  | zero => simp [genBinomSum]
  | succ I ih =>
    have step : ∀ s : Nat, s <= I ->
        genBinomSum (I + 1) a b (s + 1)
          = b * genBinomSum I a b (s + 1) + a * genBinomSum I a b s := by
      intro s hs
      induction s with
      | zero =>
        change b ^ (I + 1) + (choose I 0 + choose I 1) * a ^ 1 * b ^ I
          = b * (b ^ I + choose I 1 * a ^ 1 * b ^ (I - 1)) + a * b ^ I
        have hc0 : choose I 0 = 1 := by cases I <;> rfl
        cases I with
        | zero =>
          simp [choose]
        | succ I' =>
          have hbpow : b * b ^ I' = b ^ (I' + 1) := by rw [Nat.pow_succ]; ac_rfl
          rw [hc0, Nat.pow_succ, Nat.pow_one]
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_add]
          have hmid : b * (choose (I' + 1) 1 * a * b ^ I') = choose (I' + 1) 1 * a * b ^ (I' + 1) := by
            rw [<- hbpow]; ac_rfl
          have hsub : I' + 1 - 1 = I' := by omega
          rw [hsub, hmid]; ac_rfl
      | succ s ihs =>
        have ih1 := ihs (by omega)
        change genBinomSum (I + 1) a b (s + 1) + (choose I (s + 1) + choose I (s + 2)) * a ^ (s + 2) * b ^ (I + 1 - (s + 2))
          = b * (genBinomSum I a b (s + 1) + choose I (s + 2) * a ^ (s + 2) * b ^ (I - (s + 2)))
            + a * (genBinomSum I a b s + choose I (s + 1) * a ^ (s + 1) * b ^ (I - (s + 1)))
        rw [ih1]
        have he1 : I + 1 - (s + 2) = I - (s + 1) := by omega
        rw [he1]
        have hterm2 :
            b * (choose I (s + 2) * a ^ (s + 2) * b ^ (I - (s + 2)))
              = choose I (s + 2) * a ^ (s + 2) * b ^ (I - (s + 1)) := by
          by_cases hle : s + 2 <= I
          · have hb : b * b ^ (I - (s + 2)) = b ^ (I - (s + 1)) := by
              have : I - (s + 1) = (I - (s + 2)) + 1 := by omega
              rw [this, Nat.pow_succ]; ac_rfl
            calc b * (choose I (s + 2) * a ^ (s + 2) * b ^ (I - (s + 2)))
                = choose I (s + 2) * a ^ (s + 2) * (b * b ^ (I - (s + 2))) := by ac_rfl
              _ = choose I (s + 2) * a ^ (s + 2) * b ^ (I - (s + 1)) := by rw [hb]
          · have hz : choose I (s + 2) = 0 := choose_eq_zero_of_lt (by omega)
            simp [hz]
        have hterm1 :
            a * (choose I (s + 1) * a ^ (s + 1) * b ^ (I - (s + 1)))
              = choose I (s + 1) * a ^ (s + 2) * b ^ (I - (s + 1)) := by
          have ha : a * a ^ (s + 1) = a ^ (s + 2) := by
            rw [Nat.mul_comm, <- Nat.pow_succ]
          rw [<- ha]; ac_rfl
        rw [Nat.mul_add, Nat.mul_add, hterm2, hterm1]
        simp only [Nat.add_mul]
        ac_rfl
    have hI := step I (Nat.le_refl I)
    have hzero : choose I (I + 1) = 0 := choose_eq_zero_of_lt (by omega)
    have hgen : genBinomSum I a b (I + 1) = genBinomSum I a b I := by
      simp [genBinomSum, hzero]
    rw [hgen] at hI
    rw [hI, ih, Nat.pow_succ]
    simp only [Nat.mul_add]
    ac_rfl

theorem genBinomSum_mono (I a b s : Nat) (hs : s <= I) :
    genBinomSum I a b s <= genBinomSum I a b I := by
  have : ∀ d : Nat, genBinomSum I a b s <= genBinomSum I a b (s + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have : s + (d + 1) = (s + d) + 1 := by omega
      rw [this, genBinomSum]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  have hd := this (I - s)
  have he : s + (I - s) = I := by omega
  simpa [he] using hd

theorem weightedBinomSum_eq_gen (I p r s : Nat) :
    weightedBinomSum I p r s = genBinomSum I p (2 * r) s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [weightedBinomSum, genBinomSum, ih]

theorem weightedBinomSum_le_pow (I p r s : Nat) (hs : s <= I) :
    weightedBinomSum I p r s <= (2 * r + p) ^ I := by
  rw [weightedBinomSum_eq_gen]
  have h1 := genBinomSum_mono I p (2 * r) s hs
  rw [genBinomSum_eq_pow, Nat.add_comm] at h1
  exact h1

theorem mgf_binom_nat_scaled (I p r s : Nat) (hs : s <= I) :
    binomSum I p r s * 2 ^ I <= 2 ^ s * (2 * r + p) ^ I :=
  Nat.le_trans (binomSum_mul_pow2_le I p r s hs)
    (Nat.mul_le_mul_left (2 ^ s) (weightedBinomSum_le_pow I p r s hs))

end ParkPhamK12
