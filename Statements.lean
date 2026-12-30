import Adaptive
import Products
import ParkPhamK7
import ParkPhamK8
import ParkPhamK9
import ParkPhamK10
import ParkPhamK12Finite

/- Independently stated signatures for the proof interfaces.
These declarations are checked again when importing the compiled modules. -/
set_option autoImplicit false

namespace ParkPham.Statements

theorem tail7 : ∀ J : Nat, 43 ≤ J → 11255 ≤ 264 * J :=
  ParkPhamK7.J0_tail_all_J_ge_43

theorem exactDepth7 : ∀ J : Nat, 38 ≤ J → 9979 ≤ 264 * J :=
  ParkPhamK7.exact_depth_tail_all_J_ge_38

theorem tail8 : ∀ J : Nat, 22 ≤ J → 1795 ≤ 84 * J :=
  ParkPhamK8.J0_tail_all_J_ge_22

theorem tail9 : ∀ J : Nat, 32 ≤ J → 4157 ≤ 132 * J :=
  ParkPhamK9.J0_tail_all_J_ge_32

theorem tail10 : ∀ J : Nat, 23 ≤ J → 3049 ≤ 133 * J :=
  ParkPhamK10.J0_tail_all_J_ge_23

theorem cap7 : 263 ^ 4 < 2 ^ 19 * 10 ^ 4 := ParkPhamK7.C_prod_log2_lt_19_4
theorem cap8 : 941 ^ 4 < 2 ^ 13 * 100 ^ 4 := ParkPhamK8.C_prod_log2_lt_13_4
theorem cap9 : 2833 ^ 6 < 2 ^ 29 * 100 ^ 6 := ParkPhamK9.C_prod_log2_lt_29_6
theorem cap10 : 1819 ^ 5 < 2 ^ 21 * 100 ^ 5 := ParkPhamK10.C_prod_log2_lt_21_5

theorem product7 (f dp : Nat → Nat)
    (step : ∀ i j, 0 < i → j ≤ i / 2 → dp j * f i ≤ dp i)
    (base : ∀ i, f i ≤ dp i) :
    ∀ xs i, ParkPhamK7.isLegalPath i xs → ParkPhamK7.pathProd f i xs ≤ dp i :=
  ParkPhamK7.halving_tree_dp_sound f dp step base

theorem product8 (f dp : Nat → Nat)
    (step : ∀ i j, 0 < i → j ≤ i / 2 → dp j * f i ≤ dp i)
    (base : ∀ i, f i ≤ dp i) :
    ∀ xs i, ParkPhamK8.isLegalPath i xs → ParkPhamK8.pathProd f i xs ≤ dp i :=
  ParkPhamK8.halving_tree_dp_sound f dp step base

theorem product9 :
    3052 * 1895 * 2531 * 1602 * 1169 * 1029 * 1001 * 1001 * 1001 * 1001 * 100
      < 2833 * 1000 ^ 10 :=
  ParkPhamK9.mgf_C_prod_lt_2833_100

theorem product10 :
    1824 * 2107 * 2924 * 1436 * 1105 * 1012 * 1005 * 1001 * 1001 * 1001 * 100
      < 1819 * 1000 ^ 10 :=
  ParkPhamK10.mgf_C_prod_lt_1819_100

theorem small12 :
    10000 ^ 2 - (10000 - 3013) ^ 2 < 5452 * 10000 ∧ 2 ^ 7 * 5452 ^ 8 < 10000 ^ 8 :=
  ParkPhamK12.subcase_1a_I2_fail_lt_eps

theorem finite12 : ∀ I s : Nat, 3 ≤ I → I < 199 → 1 ≤ s → 8 * s ≤ 5 * (I + 1) →
    ParkPhamK12.binomSum I 706 294 s ^ 8 * 2 ^ (5 * (I + 1) - 8 * s) < 1000 ^ (8 * I) :=
  ParkPhamK12.finite_cdf

theorem binomial12 : ∀ I p r s : Nat, s ≤ I →
    ParkPhamK12.binomSum I p r s * 2 ^ I ≤ 2 ^ s * (2 * r + p) ^ I :=
  ParkPhamK12.mgf_binom_nat_scaled

theorem tail12 : ∀ I : Nat, 199 ≤ I →
    2 ^ (5 * (I + 1)) * 1294 ^ (8 * I) < 2000 ^ (8 * I) :=
  ParkPhamK12.mgf_tail_all_I_ge_199

theorem products :
    (tails ++ [xTail]).length = 5 ∧
    ((tails ++ [xTail]).zip
      [26298257548, 9406649350, 28145395112, 17998718837, 7979966617]).all
      (fun z => Products.check z.1 z.2) = true :=
  Products.all_products

theorem allRanks (t : Tail) (ht : t ∈ tails) (J : Nat) (h : t.first ≤ J) :
    (2 * t.price + 1000 * t.k) * t.b * t.n + t.price * t.a * t.d ≤
      (1000 * t.k - t.price) * t.b * t.n * J :=
  all_tail_thresholds t ht J h

theorem xTail7 :
    0 < 11 ∧ 0 < 8 ∧ 0 < 1 ∧ 0 < 7500 ∧
    190 + 2 + 308 = 500 ∧ 2 ^ 11 * 1000 ^ 8 < 2600 ^ 8 ∧
    799 ^ 1 < 2 ^ 3 * 100 ^ 1 ∧ 7500 * 8 < 1000 * 7 * 11 :=
  xTail_valid

theorem adaptive {σ : Type} {D d : Nat} {r : Nat → Nat} (p : Process σ D d r)
    (A B : Nat → Nat → Nat) (w : Nat → Nat)
    (hd : 0 < d) (hr : ∀ l, r l ≤ d) (hw : ∀ t, 0 < w t)
    (base : ∀ l, 0 < l → w 0 ≤ A 0 l)
    (progress : ∀ t l, B t l ≤ A t l)
    (children : ∀ t l m, 1 < l → m ≤ l / 2 → A t m ≤ B t l)
    (step : ∀ t l, w (t+1) * (r l * A t l + (d - r l) * B t l) ≤
      w t * d * A (t+1) l) :
    ∀ t x, w t * failures p t x ≤ D ^ t * A t (p.rank x) :=
  adaptive_bound p A B w hd hr hw base progress children step

end ParkPham.Statements
