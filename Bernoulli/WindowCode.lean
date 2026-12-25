module

public import Bernoulli.WindowPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overhead for the selected logarithmic scales
-/

@[expose] public section

namespace Bernoulli.Parity.Window

variable {n l u : ℕ} (w : Window n l u)
include w

theorem prices_le : secondPrice u ≤ n ∧ priceDigits u ≤ l := by
  have h1 := w.linear
  have h2 := w.small
  have hs := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 100000000000000000000000000*u+1 ≤ l by omega)
  rw [pow_succ] at hs
  have := w.lo
  unfold secondPrice priceDigits
  omega

theorem overhead_unit :
    overhead n (secondPrice u) (priceDigits u) (l/16) (ruleRadius l u) ≤
      5 * ((2:ℝ)^u)^2 * ruleRadius l u := by
  let R : ℝ := 2^u
  let K : ℝ := ruleRadius l u
  have h0 : (1:ℝ) ≤ R := w.one
  have hK : 1 ≤ K := by
    unfold K ruleRadius
    exact_mod_cast (Nat.one_le_pow (l-10*u) 2 (by decide))
  have hR : 0 ≤ R := zero_le_one.trans h0
  have hk := zero_le_one.trans hK
  have hl := w.log_upper.trans w.mid_real
  have h1 : Real.log ((secondPrice u:ℝ)+1) ≤ R := by
    refine (Real.log_le_log (by positivity) ?_).trans hl
    exact add_le_add (Nat.cast_le.mpr w.prices_le.1) le_rfl
  have h2 : Real.log 2 ≤ R :=
    le_trans (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) h0
  have h3 : (priceDigits u:ℝ) ≤ R := (Nat.cast_le.mpr w.prices_le.2).trans w.mid_real
  have h4 : (1:ℝ) / ((l/16:ℕ)+1:ℝ) ≤ 1 :=
    div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
  unfold overhead
  have h5 := mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk)
  refine (add_le_add (add_le_add h2 h1)
    (mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity))).trans ?_
  · refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h3
      (show 0 ≤ 1 + 2 * K * R by positivity))).trans ?_
    change R + R + R * (1 + 2*K*R) ≤ 5 * R^2 * K
    nlinarith only [mul_le_mul_of_nonneg_left hK (sq_nonneg R),
      mul_le_mul_of_nonneg_left h0 hR]

theorem overhead_bound :
    10000000000000000000 * overhead n (secondPrice u) (priceDigits u)
      (l/16) (ruleRadius l u) * ((2:ℝ)^u)^2 ≤ n := by
  have ht : (100000000000000000000:ℝ) ≤ ((2:ℝ)^u)^6 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (show 1 ≤ 6 by decide))
    rw [pow_one]
    linarith only [w.base]
  have h := mul_le_mul_of_nonneg_right ht
    (show (0:ℝ) ≤ ((2:ℝ)^u)^4 * (ruleRadius l u:ℝ) by positivity)
  have h1 := mul_le_mul_of_nonneg_right w.overhead_unit (sq_nonneg ((2:ℝ)^u))
  linarith only [h,h1,w.radius_bound]

end Bernoulli.Parity.Window
