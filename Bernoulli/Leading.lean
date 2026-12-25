module

public import Bernoulli.Pairs
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contribution from repeated rows and the exact residual criterion

The main asymptotic for singularity is equivalent to a little-o bound on the
probability of singularity without an equal or opposite pair. The lower bound
and the criterion below are unconditional.
-/

public section

namespace Bernoulli

open Filter Topology Asymptotics

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)

theorem d_le_scale (n : ℕ) : d n ≤ scale n := by
  refine (repeated_bounds n).2.trans ?_
  unfold scale
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : n*n-n ≤ n^2 := by rw [sq]; exact Nat.sub_le _ _
  exact_mod_cast this

theorem scale_error (n : ℕ) (hn : 0 < n) :
    scale n - (n : ℝ) * (1/2 : ℝ)^n - 2 * scale n ^ 2 ≤ d n := by
  have hsub : n ≤ n*n := Nat.le_mul_of_pos_right n hn
  have hc : (((n*n-n).choose 2 : ℕ) : ℝ) ≤ ((n : ℝ)^2) ^ 2 := by
    have h : n*n-n ≤ n^2 := by rw [sq]; exact Nat.sub_le _ _
    exact_mod_cast (Nat.choose_le_pow (n*n-n) 2).trans (Nat.pow_le_pow_left h 2)
  have hb := (repeated_bounds n).1
  have he : ((n*n-n : ℕ) : ℝ) = (n : ℝ) * n - n := by
    rw [Nat.cast_sub hsub, Nat.cast_mul]
  rw [he] at hb
  unfold scale
  refine le_trans ?_ hb
  have hmul := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 2 * ((1/2 : ℝ)^n)^2 by positivity)
  linarith only [hmul]

theorem d_ratio_lower (n : ℕ) (hn : 0 < n) :
    1 - 1/(n : ℝ) - 2 * scale n ≤ d n / scale n := by
  rw [le_div_iff₀ (scale_pos hn)]
  refine le_trans ?_ (scale_error n hn)
  apply le_of_eq
  unfold scale
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- The probability of a repeated pair alone is asymptotic to `n² 2⁻ⁿ`. -/
theorem repeated_asymptotic : Tendsto (fun n => d n / scale n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => 1 - 1/(n : ℝ) - 2 * scale n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).sub (scale_tendsto.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => d_ratio_lower n hn
  · exact (eventually_gt_atTop 0).mono fun n hn =>
      (div_le_one (scale_pos hn)).mpr (d_le_scale n)

theorem d_le_p (n : ℕ) : d n ≤ p n := by
  rw [prob_decomposition]
  exact le_add_of_nonneg_right (prob_nonneg _)

/-- The one-sided lower estimate for the probability of singularity. -/
theorem singular_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * scale n ≤ p n := by
  filter_upwards [repeated_asymptotic.eventually (lt_mem_nhds (sub_lt_self 1 hε)),
    eventually_gt_atTop 0] with n hn hn'
  exact ((le_div_iff₀ (scale_pos hn')).mp (le_of_lt hn)).trans (d_le_p n)

/-- The leading term for all singular matrices is equivalent to precisely
the corresponding little-o estimate for the remaining event. -/
theorem main_iff_residual :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => r n / scale n) atTop (𝓝 0) := by
  constructor
  · intro h
    have h' := h.sub repeated_asymptotic
    simpa only [prob_decomposition, add_div, add_sub_cancel_left, sub_self] using h'
  · intro h
    have h' := repeated_asymptotic.add h
    simpa only [prob_decomposition, add_div, add_zero] using h'

theorem main_iff_littleO :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔ r =o[atTop] scale := by
  rw [main_iff_residual, isLittleO_iff_tendsto']
  exact (eventually_gt_atTop 0).mono fun n hn h => False.elim ((scale_pos hn).ne' h)

end Bernoulli
