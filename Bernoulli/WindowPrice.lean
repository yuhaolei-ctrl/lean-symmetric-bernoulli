module

public import Bernoulli.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Prices for the subspace and tuple choices
-/

@[expose] public section

namespace Bernoulli.Parity

def firstPrice (u : ℕ) := 2^(1000000000000000*u)
def secondPrice (u : ℕ) := 2^(100000000000000000000000000*u)
def priceDigits (u : ℕ) := 2*(100000000000000000000000000*u)
def ruleRadius (l u : ℕ) := 2^(l-10*u)

theorem log_power_lower (s : ℕ) : (s:ℝ) ≤ 2 * Real.log ((2^s:ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hl : (1/2:ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    linarith only [this]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]

theorem log_power_upper (s : ℕ) : Real.log ((2^s:ℕ):ℝ) ≤ s := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]

namespace Window

variable {n l u : ℕ} (w : Window n l u)
include w

theorem base : (1000000000000000000000000000000:ℝ) ≤ 2^u := by
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) w.small)
  norm_num

theorem one : (1:ℝ) ≤ 2^u := by linarith only [w.base]

theorem u_real : (1:ℝ) ≤ u := by exact_mod_cast (by have := w.small; omega : 1 ≤ u)

theorem u_le : (u:ℝ) ≤ 2^u := by
  have := w.linear
  exact (Nat.cast_le.mpr (show u ≤ l by omega)).trans w.mid_real

theorem first_pos : 0 < Real.log (firstPrice u) := by
  apply Real.log_pos
  have := w.small
  exact_mod_cast (one_lt_pow₀ (show 1 < (2:ℕ) by decide)
    (by omega : 1000000000000000*u ≠ 0))

theorem second_log : 1 ≤ Real.log (secondPrice u) := by
  have hh := log_power_lower (100000000000000000000000000*u)
  change (_:ℝ) ≤ 2 * Real.log (secondPrice u) at hh
  push_cast at hh
  linarith only [hh,w.u_real]

theorem parameters : Parameters n (secondPrice u) 2 (priceDigits u) (l/16) (ruleRadius l u) := by
  have ht := w.linear
  have hu := w.small
  constructor
  · exact Nat.two_pow_pos _
  · exact w.second_log
  · unfold secondPrice priceDigits
    rw [← pow_succ',← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · unfold secondPrice ruleRadius
    have h1 := Nat.mul_le_mul_right (4^(l/16+1)) (Nat.mul_le_mul_left (2^(100000000000000000000000000*u)) w.hi.le)
    refine h1.trans ?_
    rw [← pow_add,show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem digits_cost :
    4000000000 * (priceDigits u:ℝ) * Real.log (secondPrice u) ≤ (l/16:ℕ) + (1:ℝ) := by
  have hh := log_power_upper (100000000000000000000000000*u)
  have ht : (10000000000000000000000000000000000000000000000000000000000000000000000:ℝ) * (u:ℝ)^2 ≤ l := by exact_mod_cast w.gap
  have hu : (l:ℝ) ≤ 16 * ((l/16:ℕ):ℝ) + 16 := by
    exact_mod_cast (by omega : l ≤ 16 * (l/16) + 16)
  unfold priceDigits secondPrice
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  push_cast
  linarith only [ht,hu,sq_nonneg (u:ℝ)]

theorem radius_bound : (ruleRadius l u:ℝ) * ((2:ℝ)^u)^10 ≤ 2*n := by
  have h1 := w.linear
  have hh : ruleRadius l u * ((2:ℕ)^u)^10 ≤ 2*n := by
    rw [ruleRadius,← pow_mul,← pow_add,show l-10*u+u*10 = l by omega]
    exact w.lo
  exact_mod_cast hh

end Window

end Bernoulli.Parity
