/-
The same tail rows are queried from the compiled module during certificate
replay. The arithmetic tests bind the units of each row and the precise cut.
The companion must establish its product cap for these parameters.
-/
set_option autoImplicit false

namespace ParkPham

structure Tail where
  k : Nat
  price : Nat     -- thousandths of L
  theta : Nat     -- thousandths of theta
  terminal : Nat  -- singleton reserve in thousandths
  high : Nat      -- geometric reserve in thousandths
  cap : Nat       -- hundredths of C
  first : Nat     -- first J in the infinite tail
  n : Nat         -- n/d < log₂ theta
  d : Nat
  a : Nat         -- log₂ C < a/b
  b : Nat
  low : List Nat  -- remaining reserves in thousandths

def k7Tail : Tail :=
  ⟨7, 5800, 1800, 140, 4, 2630, 43, 11, 13, 19, 4, [356]⟩

/-- The same product applies at exact depth J = bit_length(l).
    Its rank cutoff uses the separate inequality in ParkPhamK7. -/
def exactDepthTail : Tail := { k7Tail with first := 38 }

def tails : List Tail :=
  [k7Tail,
   ⟨8, 5900, 1700, 140, 2, 941, 22, 13, 17, 13, 4, [358]⟩,
   ⟨9, 7000, 1800, 112, 1, 2833, 32, 11, 13, 29, 6, [55,149,98,54,20,8,2,1]⟩,
   ⟨10, 7200, 1700, 130, 1, 1819, 23, 19, 25, 21, 5, [45,125,95,60,32,8,3,1]⟩]

def Tail.row (t : Tail) : List Nat :=
  [t.k, t.price, t.theta, t.terminal, t.high, t.cap, t.first, t.n, t.d, t.a, t.b] ++ t.low

/-- Shared bound on the x-tail within finite groups, paid at K=7 even
for larger K. A zero first index indicates no rank-only threshold. -/
def xTail : Tail :=
  ⟨7,7500,2600,190,2,799,0,11,8,3,1,[308]⟩

/-- K12 uses the uniform binomial method. Record K, the I=2 price and reserve
in thousandths, its retry fraction, the general price, reserve and retry
fraction, first tail I and the price/K fraction. -/
def spec : List (List Nat) :=
  tails.map Tail.row ++
    [[12,6000,200,3013,10000,7500,164,294,1000,199,5,8], xTail.row, exactDepthTail.row]

/-- Clear denominators in
(K/L − 1) J ≥ 2 + K/L + (a/b)/(n/d). -/
def Tail.threshold (t : Tail) (J : Nat) : Prop :=
  (2 * t.price + 1000 * t.k) * t.b * t.n + t.price * t.a * t.d ≤
    (1000 * t.k - t.price) * t.b * t.n * J

def Tail.xValid (t : Tail) : Prop :=
  0 < t.n ∧ 0 < t.d ∧ 0 < t.b ∧ 0 < t.price ∧
  t.terminal + t.high + t.low.sum = 500 ∧
  2 ^ t.n * 1000 ^ t.d < t.theta ^ t.d ∧
  t.cap ^ t.b < 2 ^ t.a * 100 ^ t.b ∧
  t.price * t.d < 1000 * t.k * t.n

theorem xTail_valid : xTail.xValid := by
  unfold Tail.xValid
  decide

def Tail.valid (t : Tail) : Prop :=
  t.xValid ∧ t.price < 1000 * t.k ∧ t.threshold t.first

instance (t : Tail) : Decidable t.valid := by
  unfold Tail.valid Tail.xValid Tail.threshold
  infer_instance

theorem tails_valid : ∀ t ∈ tails, t.valid := by
  have rows : tails.all (fun t => decide t.valid) = true := by decide
  exact fun t ht => of_decide_eq_true (List.all_eq_true.mp rows t ht)

theorem all_tail_thresholds (t : Tail) (ht : t ∈ tails) (J : Nat) (hj : t.first ≤ J) :
    t.threshold J := by
  obtain ⟨_, _, h⟩ := tails_valid t ht
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hj)

end ParkPham
