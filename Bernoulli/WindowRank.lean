module

public import Bernoulli.WindowCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Height at the selected scales
-/

@[expose] public section

namespace Bernoulli.Parity.Window

variable {n l u r : ℕ} (w : Window n l u) (hr : (n:ℝ) ≤ r * ((2:ℝ)^u)^2)

include w hr

theorem rank_large : ((2:ℝ)^u)^198 ≤ r := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((2:ℝ)^u)^2 by positivity)
  rw [← pow_add]
  exact w.real_large.trans hr

theorem rank_linear : 100000000000000000000 * (u+1:ℕ) ≤ r := by
  have h1 : ((2:ℝ)^u)^2 ≤ r :=
    (pow_le_pow_right₀ w.one (show 2 ≤ 198 by decide)).trans (w.rank_large hr)
  have h2 := mul_le_mul_of_nonneg_right w.base (zero_le_one.trans w.one)
  have ht : 100000000000000000000 * ((u:ℝ)+1) ≤ r := by
    linarith only [w.u_le,w.one,h1,h2]
  exact_mod_cast ht

theorem rank_log : Real.log ((n:ℝ)/r) ≤ 2 * u := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) w.large
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) (w.rank_linear hr)
  have hh := Real.log_le_log (show 0 < (n:ℝ)/r by positivity)
    (show (n:ℝ)/r ≤ ((2:ℝ)^u)^2 from (div_le_iff₀ (by positivity)).mpr
      (hr.trans (mul_comm _ _).le))
  rw [Real.log_pow] at hh
  have ht := log_power_upper u
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht
  push_cast at hh
  linarith only [hh,ht]

theorem height_extra :
    l * ((1/2:ℝ)^(5*u) * (r * Real.log 2) + 2^(20*(5*u))) ≤ 2 * r := by
  have h1 : (l:ℝ) * (1/2:ℝ)^(5*u) ≤ 1 := by
    rw [one_div_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact w.mid_real.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : (l:ℝ) * 2^(20*(5*u)) ≤ r := by
    refine (mul_le_mul_of_nonneg_right w.mid_real (by positivity :
      (0:ℝ) ≤ 2^(20*(5*u)))).trans ?_
    rw [← pow_add]
    refine le_trans ?_ (w.rank_large hr)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ r * Real.log 2 from
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  linarith only [hh,h2,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]

theorem height : heightCost n r 1 (5*u) l ≤ 250 * (r:ℝ) * u := by
  have ht : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh : Real.log (8*(1:ℝ)+1) ≤ 8 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8*1+1)]
  have hr0 := Nat.cast_nonneg (α := ℝ) r
  unfold heightCost
  push_cast
  have h1 := w.height_extra hr
  have h2 := mul_le_mul_of_nonneg_left (w.rank_log hr) hr0
  have h3 := mul_le_mul_of_nonneg_left w.u_real hr0
  have h4 := mul_le_mul_of_nonneg_left hh hr0
  have h5 := mul_le_mul_of_nonneg_left ht (mul_nonneg hr0 (Nat.cast_nonneg (α := ℝ) u))
  have h6 : (r:ℝ) * (1 + Real.log ((n:ℝ)/r)) + 2 *
      (r * (20*(5*(u:ℝ))*Real.log 2 + Real.log (8*1+1))) + 4*r ≤ 250 * r * u := by
    ring_nf at h2 h3 h4 h5 ⊢
    linarith! only [h2,h3,h4,h5,hr0]
  linarith! only [h1,h6]

end Bernoulli.Parity.Window
