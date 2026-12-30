import ParkPhamK12

/- Kernel replay of the entire finite K=12 sweep.  Each row carries
   C(i,s) and the scaled partial sum, avoiding exponential recomputation
   of Pascal's recursion.  No external input or native evaluation. -/
set_option autoImplicit false

namespace ParkPhamK12

private theorem choose_step (n k : Nat) :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  induction n generalizing k with
  | zero => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have first := ih 0
      have one : choose n 0 = 1 := by cases n <;> rfl
      simp [one] at first
      simp [choose, one, first, Nat.add_comm]
    | succ k =>
      by_cases eq : k ≥ n
      · have h : n + 1 < k + 1 + 1 := by omega
        rw [choose_eq_zero_of_lt h, show n + 1 - (k + 1) = 0 by omega]
        simp
      have sub : n + 1 - (k + 1) = n - k := by omega
      have sub' : n - k = n - (k + 1) + 1 := by omega
      change (choose n (k + 1) + choose n (k + 1 + 1)) * (k + 1 + 1) =
        (choose n k + choose n (k + 1)) * (n + 1 - (k + 1))
      rw [sub, Nat.add_mul, Nat.add_mul, ih (k + 1),
          Nat.mul_succ, ih k, sub', Nat.mul_succ (choose n (k + 1))]
      omega

def checkRow (i : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | left + 1, s, c, acc =>
      let next := c * (i - s) / (s + 1)
      let total := acc + next * 706 ^ (s + 1) * 294 ^ (i - (s + 1))
      decide (total ^ 8 * 2 ^ (5 * (i + 1) - 8 * (s + 1)) < 1000 ^ (8 * i))
        && checkRow i left (s + 1) next total

def checkRows : Nat → Bool
  | 0 => true
  | n + 1 =>
      let i := n + 3
      checkRow i (5 * (i + 1) / 8) 0 1 (294 ^ i) && checkRows n

private theorem checkRow_sound (i n s : Nat)
    (ok : checkRow i n s (choose i s) (binomSum i 706 294 s) = true) :
    ∀ t : Nat, s < t → t ≤ s + n →
      binomSum i 706 294 t ^ 8 * 2 ^ (5 * (i + 1) - 8 * t) < 1000 ^ (8 * i) := by
  induction n generalizing s with
  | zero => intro t gt le; omega
  | succ n ih =>
    have next : choose i s * (i - s) / (s + 1) = choose i (s + 1) := by
      rw [← choose_step, Nat.mul_div_cancel _ (by omega)]
    simp only [checkRow, next, ← binomSum.eq_2, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro t gt le
    by_cases eq : t = s + 1
    · rw [eq]; exact ok.1
    · exact ih (s + 1) ok.2 t (by omega) (by omega)

private theorem checkRows_get (n : Nat) (ok : checkRows n = true) :
    ∀ i : Nat, 3 ≤ i → i < n + 3 →
      checkRow i (5 * (i + 1) / 8) 0 1 (294 ^ i) = true := by
  induction n with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [checkRows, Bool.and_eq_true] at ok
    intro i lo hi
    by_cases eq : i = n + 3
    · rw [eq]; exact ok.1
    · exact ih ok.2 i lo (by omega)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
private theorem checked : checkRows 196 = true := by decide +kernel

/-- Every finite pair, including the upper endpoints with empty x-domain.
    Taking eighth roots after dividing by 1000^(8*I) bounds the scaled
    binomial CDF strictly below 2^(s - 5*(I+1)/8). -/
theorem finite_cdf (I s : Nat) (hI : 3 ≤ I) (hI' : I < 199)
    (hs : 1 ≤ s) (hs' : 8 * s ≤ 5 * (I + 1)) :
    binomSum I 706 294 s ^ 8 * 2 ^ (5 * (I + 1) - 8 * s) < 1000 ^ (8 * I) := by
  have h := checkRows_get 196 checked I hI hI'
  have h0 : choose I 0 = 1 := by cases I <;> rfl
  rw [← h0] at h
  exact checkRow_sound I _ 0 h s hs (by omega)

end ParkPhamK12
