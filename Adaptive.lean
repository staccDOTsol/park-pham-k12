/-
Integer coverage and a comparison principle for adaptive halving.
No assumption of a preselected path, independence of the attempts or
commutation of a maximum with an expectation is needed.
-/
set_option autoImplicit false

namespace ParkPham

/-- Level j + 1 is the integer interval (2^j, 2^(j+1)].
Use l−1 so an exact power belongs to the preceding interval. -/
theorem dyadic_iff {l j : Nat} (hl : 2 ≤ l) :
    (l - 1).log2 = j ↔ 2 ^ j < l ∧ l ≤ 2 ^ (j + 1) := by
  have hn : l - 1 ≠ 0 := by omega
  have lo := @Nat.le_log2 (l - 1) j hn
  have hi := @Nat.log2_lt (l - 1) (j + 1) hn
  omega

/-- The finite groups instead use [2^j, 2^(j+1)). -/
theorem floor_dyadic_iff {l j : Nat} (hl : 0 < l) :
    l.log2 = j ↔ 2 ^ j ≤ l ∧ l < 2 ^ (j + 1) := by
  have lo := @Nat.le_log2 l j (Nat.ne_of_gt hl)
  have hi := @Nat.log2_lt l (j + 1) (Nat.ne_of_gt hl)
  omega

theorem floor_child_level {l m j : Nat} (hl : l < 2 ^ (j + 1)) (hm : m ≤ l / 2) :
    m < 2 ^ j := by
  rw [Nat.pow_succ] at hl
  omega

/-- A positive child on any legal path lies at least one level below
the parent's upper endpoint. -/
theorem child_level {l m j : Nat} (hl : l ≤ 2 ^ (j + 1)) (hm : m ≤ l / 2) :
    m ≤ 2 ^ j := by
  rw [Nat.pow_succ] at hl
  omega

/-- An arbitrary legal path from l < 2^n visits at most n positive ranks,
including the terminal singleton. The list contains only positive ranks. -/
def halving : Nat → List Nat → Prop
  | _, [] => True
  | l, m :: ms => 0 < m ∧ m ≤ l / 2 ∧ halving m ms

theorem depth {l n : Nat} {ms : List Nat} (hl : 0 < l) (hu : l < 2 ^ n)
    (hp : halving l ms) : ms.length + 1 ≤ n := by
  induction n generalizing l ms with
  | zero => simp at hu; omega
  | succ n ih =>
    cases ms with
    | nil => simp
    | cons m ms =>
      obtain ⟨hm, hhalf, htail⟩ := hp
      rw [Nat.pow_succ] at hu
      exact Nat.succ_le_succ (ih hm (by omega) htail)

/-- A step has D equiprobable outcomes, with repetition allowed. Outcomes
omitted from both lists terminate successfully. The state may contain the
full history. r(l)/d bounds the conditional probability of a retry. -/
structure Process (σ : Type) (D d : Nat) (r : Nat → Nat) where
  rank : σ → Nat
  positive : ∀ x, 0 < rank x
  retry : σ → List σ
  advance : σ → List σ
  size : ∀ x, (retry x).length + (advance x).length ≤ D
  rate : ∀ x, d * (retry x).length ≤ D * r (rank x)
  same : ∀ x y, y ∈ retry x → rank y = rank x
  child : ∀ x y, y ∈ advance x → 1 < rank x ∧ rank y ≤ rank x / 2

variable {σ : Type} {D d : Nat} {r : Nat → Nat}

/-- Count failure strings of length t from unfinished state x. -/
def failures (p : Process σ D d r) : Nat → σ → Nat
  | 0 => fun _ => 1
  | t + 1 => fun x =>
    ((p.retry x).map (failures p t)).sum + ((p.advance x).map (failures p t)).sum

private theorem sum_le {f : σ → Nat} {s b : Nat} {xs : List σ}
    (h : ∀ y ∈ xs, s * f y ≤ b) : s * (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul, Nat.add_comm _ b]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Replacing the actual retry mass by its upper bound is safe when the
retry estimate U is at least the estimate V for progress. -/
private theorem mixture {a b u v R : Nat}
    (hsize : a + b ≤ D) (hmass : d * a ≤ D * R) (hr : R ≤ d) (hv : v ≤ u) :
    d * (a * u + b * v) ≤ D * (R * u + (d - R) * v) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hv
  have eq (k l : Nat) : k * (v + z) + l * v = (k + l) * v + k * z := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_right_comm]
  rw [eq, eq, Nat.add_sub_of_le hr, Nat.mul_add d, Nat.mul_add D,
      ← Nat.mul_assoc d, ← Nat.mul_assoc d, ← Nat.mul_assoc D, ← Nat.mul_assoc D,
      Nat.mul_comm D d]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize))
    (Nat.mul_le_mul_right _ hmass)

/-- A(t,l)/w(t) bounds the probability of failure with t attempts remaining.
B(t,l)/w(t) bounds every possible child, at that same remaining horizon.
For a finite CDF use the complement of its lower table and constant scale.
For an exponential estimate one can take w(t) proportional to theta^t.
The inequality in step permits outward rounding. -/
theorem adaptive_bound (p : Process σ D d r)
    (A B : Nat → Nat → Nat) (w : Nat → Nat)
    (hd : 0 < d) (hr : ∀ l, r l ≤ d) (hw : ∀ t, 0 < w t)
    (base : ∀ l, 0 < l → w 0 ≤ A 0 l)
    (progress : ∀ t l, B t l ≤ A t l)
    (children : ∀ t l m, 1 < l → m ≤ l / 2 → A t m ≤ B t l)
    (step : ∀ t l, w (t+1) * (r l * A t l + (d - r l) * B t l) ≤
      w t * d * A (t+1) l)
    (t : Nat) (x : σ) :
    w t * failures p t x ≤ D ^ t * A t (p.rank x) := by
  induction t generalizing x with
  | zero => simpa [failures] using base (p.rank x) (p.positive x)
  | succ t ih =>
    let l := p.rank x
    let a := (p.retry x).length
    let b := (p.advance x).length
    have hstay (y : σ) (hy : y ∈ p.retry x) :
        w t * failures p t y ≤ D ^ t * A t l := by
      simpa only [p.same x y hy] using ih y
    have hgo (y : σ) (hy : y ∈ p.advance x) :
        w t * failures p t y ≤ D ^ t * B t l := by
      obtain ⟨hl, hm⟩ := p.child x y hy
      exact Nat.le_trans (ih y) (Nat.mul_le_mul_left _ (children t l _ hl hm))
    have hs : w t * failures p (t+1) x ≤ D ^ t * (a * A t l + b * B t l) := by
      rw [failures, Nat.mul_add, Nat.mul_add (D^t), Nat.mul_left_comm (D^t) a,
          Nat.mul_left_comm (D^t) b]
      exact Nat.add_le_add (sum_le hstay) (sum_le hgo)
    have mix := mixture (p.size x) (p.rate x) (hr l) (progress t l)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (hw t) hd)
    calc
      w t * d * (w (t+1) * failures p (t+1) x)
          = w (t+1) * d * (w t * failures p (t+1) x) := by ac_rfl
      _ ≤ w (t+1) * d * (D^t * (a * A t l + b * B t l)) := Nat.mul_le_mul_left _ hs
      _ = D^t * w (t+1) * (d * (a * A t l + b * B t l)) := by ac_rfl
      _ ≤ D^t * w (t+1) * (D * (r l * A t l + (d - r l) * B t l)) := Nat.mul_le_mul_left _ mix
      _ = D^(t+1) * (w (t+1) * (r l * A t l + (d - r l) * B t l)) := by
        rw [Nat.pow_succ]; ac_rfl
      _ ≤ D^(t+1) * (w t * d * A (t+1) l) := Nat.mul_le_mul_left _ (step t l)
      _ = w t * d * (D^(t+1) * A (t+1) l) := by ac_rfl

end ParkPham
