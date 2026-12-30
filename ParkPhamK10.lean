/-
ParkPhamK10.lean
Author: @staccoverflow

Standalone Lean 4.37.1 arithmetic lemmas for the K = 10 companion.
The theorems below prove exactly the displayed integer statements.
Numerical enclosures, the finite certificate replay, and the application
to the hypergraph process are separate obligations.
-/

set_option autoImplicit false

namespace ParkPhamK10

/-- Exact Nat binomial coefficient. -/
def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Factorial. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Theorem 1: Exact budget sum M_0 + ... + M_8 + M_tail = 1/2 (in units of 1/1000). -/
theorem budgets_sum_exact :
    130 + 45 + 125 + 95 + 60 + 32 + 8 + 3 + 1 + 1 = 500 := by
  decide

/-- Theorem 2: Infinite geometric-tail ratio condition for L_tail = 7.2 = 36/5:
    4 / L_tail = 5/9, and 2 * (5/9)^128 <= 1/2 (i.e. 4 * 5^128 <= 9^128). -/
theorem geom_tail_ratio_ok :
    4 * 5 ^ 128 <= 9 ^ 128 := by
  decide

/-- Theorem 3: Degree-seven Taylor lower bound for exp(936/1000).
    The integer terms sum to 2549742 in millionths. This suffices for
    the same 3922/10000 rate used by mgf_factors_exact. -/
theorem rho_0_taylor_terms_lb :
    438048 * (1000 ^ 2 * fact 2) <= 1000000 * 936 ^ 2 /\
    136670 * (1000 ^ 3 * fact 3) <= 1000000 * 936 ^ 3 /\
    31981 * (1000 ^ 4 * fact 4) <= 1000000 * 936 ^ 4 /\
    5986 * (1000 ^ 5 * fact 5) <= 1000000 * 936 ^ 5 /\
    933 * (1000 ^ 6 * fact 6) <= 1000000 * 936 ^ 6 /\
    124 * (1000 ^ 7 * fact 7) <= 1000000 * 936 ^ 7 := by
  decide

theorem rho_0_taylor_lt :
    3922 * (1000000 + 936000 + 438048 + 136670 + 31981 + 5986 + 933 + 124) > 10000 * 1000000 := by
  decide

/-- Theorem 4: Exact level j=1 (l_i = 2) bound at L = 36/5, M_1 = 45/1000:
    E_1 = (5/36)^2 = 25/1296, rho_1 = (25/1296) / (45/1000) < 4287/10000. -/
theorem rho_1_lt :
    25 * 1000 * 10000 < 1296 * 45 * 4287 := by
  decide

/-- Theorem 5: Exact level j=2 (l_i in {3, 4}) bound at L = 36/5, M_2 = 125/1000:
    At l_i = 3: E = 3*(5/36)^2 + (5/36)^3 = 2825/46656.
    At l_i = 4: E = 4*(5/36)^3 + (5/36)^4 = 18625/1679616.
    Both satisfy E / (125/1000) < 4845/10000. -/
theorem rho_2_exact_nums :
    (choose 3 2 * 5 ^ 2 * 36 + choose 3 3 * 5 ^ 3 = 2825) /\
    (choose 4 3 * 5 ^ 3 * 36 + choose 4 4 * 5 ^ 4 = 18625) /\
    (36 ^ 3 = 46656) /\
    (36 ^ 4 = 1679616) := by
  decide

theorem rho_2_lt :
    (2825 * 1000 * 10000 < 46656 * 125 * 4845) /\
    (18625 * 1000 * 10000 < 1679616 * 125 * 4845) := by
  decide

/-- Theorem 6: Exact `x_slack > 0` without any logarithm!
    10 / 7.2 > 1 / log2(1.7)
    iff  log2(1.7) > 7.2 / 10 = 18/25
    iff  1.7^25 > 2^18
    iff  17^25 > 2^18 * 10^25.
    -/
theorem x_slack_positive_exact :
    2 ^ 18 * 10 ^ 25 < 17 ^ 25 := by
  decide

/-- Theorem 7: A lower bound of 19/25 on log2(1.7). -/
theorem log2_17_gt_19_25 :
    2 ^ 19 * 10 ^ 25 < 17 ^ 25 := by
  decide

/-- Theorem 8: 10/7.2 - 25/19 = 25/342. -/
theorem x_slack_rational_exact :
    25 * 19 - 25 * 18 = 25 /\ 18 * 19 = 342 := by
  decide

/-- Theorem 9: Exact MGF factor upper bounds `(1 - r) / (1 - (17/10) * r) <= f_num / 1000`
    for each certified level rho_0..rho_8 (strictly increasing in r for r < 10/17). -/
def mgfFactorOK (r_num r_den f_num f_den : Nat) : Prop :=
  17 * r_num < 10 * r_den /\
  (r_den - r_num) * 10 * f_den <= (10 * r_den - 17 * r_num) * f_num

theorem mgf_factors_exact :
    mgfFactorOK 3922 10000 1824 1000 /\
    mgfFactorOK 4287 10000 2107 1000 /\
    mgfFactorOK 4845 10000 2924 1000 /\
    mgfFactorOK 3022 10000 1436 1000 /\
    mgfFactorOK 1193 10000 1105 1000 /\
    mgfFactorOK 164 10000 1012 1000 /\
    mgfFactorOK 65 10000 1005 1000 /\
    mgfFactorOK 1 100000 1001 1000 /\     -- j=7: rho<=1e-5     -> f<=1.001
    mgfFactorOK 1 1000000 1001 1000 := by -- j=8: rho<=1e-6     -> f<=1.001
  unfold mgfFactorOK
  decide

/-- Theorem 10: The product of all nine bounds and the tail factor is below 18.19. -/
theorem mgf_C_prod_lt_1819_100 :
    1824 * 2107 * 2924 * 1436 * 1105 * 1012 * 1005 * 1001 * 1001 * 1001 * 100
      < 1819 * 1000 ^ 10 := by
  decide

/-- Verify 18.19 < 2^(17/4) = 2^4.25 (since 1819^4 < 2^17 * 100^4!). -/
theorem C_prod_log2_lt_17_4 :
    1819 ^ 4 < 2 ^ 17 * 100 ^ 4 := by
  decide

/-- Theorem 11: Exact pure-Nat Geometric-MGF finite-sum bound!
    For any r, th, d : Nat with th * r < d (i.e. (th * r) / d < 1), and any n : Nat:
      sum_{k=0}^{n} (th * r)^k * d^(n - k) * (d - th * r) <= d^(n + 1).
    Proof: exact telescoping identity!
      (sum_{k=0}^{n} a^k * d^(n-k)) * (d - a) + a^(n+1) = d^(n+1). -/
def geomSeries (a d : Nat) : Nat -> Nat
  | 0 => 1
  | n + 1 => geomSeries a d n * d + a ^ (n + 1)

theorem geomSeries_telescope (a d n : Nat) (h : a <= d) :
    geomSeries a d n * (d - a) + a ^ (n + 1) = d ^ (n + 1) := by
  induction n with
  | zero =>
    simp [geomSeries]
    omega
  | succ n ih =>
    simp only [geomSeries]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d (d - a), <- Nat.mul_assoc]
    have hsub : a ^ (n + 1) * (d - a) + a ^ (n + 2) = a ^ (n + 1) * d := by
      rw [Nat.mul_sub_left_distrib]
      have hpow : a ^ (n + 2) = a ^ (n + 1) * a := rfl
      rw [hpow]
      exact Nat.sub_add_cancel (Nat.mul_le_mul_left _ h)
    calc geomSeries a d n * (d - a) * d + a ^ (n + 1) * (d - a) + a ^ (n + 2)
        = geomSeries a d n * (d - a) * d + (a ^ (n + 1) * (d - a) + a ^ (n + 2)) := by
            rw [Nat.add_assoc]
      _ = geomSeries a d n * (d - a) * d + a ^ (n + 1) * d := by rw [hsub]
      _ = (geomSeries a d n * (d - a) + a ^ (n + 1)) * d := by rw [Nat.add_mul]
      _ = d ^ (n + 1) * d := by rw [ih]
      _ = d ^ (n + 2) := rfl

theorem geomSeries_mul_le (a d n : Nat) (h : a <= d) :
    geomSeries a d n * (d - a) <= d ^ (n + 1) := by
  have ht := geomSeries_telescope a d n h
  omega

/-- The earlier 17/4 bound for log2(18.19) suffices from J = 24. -/
theorem J0_tail_all_J_ge_24 :
    ∀ J : Nat, J >= 24 ->
      (61 * 38 + 425 * 9) <= 266 * J := by
  intro J hJ
  omega

/-- The sharper cap log2(18.19) < 21/5 includes J = 23. -/
theorem C_prod_log2_lt_21_5 :
    1819 ^ 5 < 2 ^ 21 * 100 ^ 5 := by
  decide

/-- (7/18) J >= 61/18 + (21/5)/(19/25) = 61/18 + 105/19. -/
theorem J0_tail_all_J_ge_23 :
    ∀ J : Nat, J >= 23 ->
      (61 * 19 + 105 * 18) <= 133 * J := by
  intro J hJ
  omega

end ParkPhamK10
