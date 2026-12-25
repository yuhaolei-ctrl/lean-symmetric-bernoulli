module

public import Bernoulli.TwoCases
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact remaining probability criterion
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

theorem screen_ratio (n : ℕ) :
    (1/2:ℝ)^(n+1) * screenAvg n / scale (n+1) = screenAvg n / ((n:ℝ)+1)^2 := by
  rw [scale,Nat.cast_add,Nat.cast_one]
  field_simp

theorem main_iff_hard :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => hardProb n / scale (n+1)) atTop (𝓝 0) := by
  rw [main_iff_simple, ← tendsto_add_atTop_iff_nat 1]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · exact fun n => div_nonneg (prob_nonneg _) (scale_pos (by omega)).le
    · exact fun n => div_le_div_of_nonneg_right (prob_mono fun _ h => h.1) (scale_pos (by omega)).le
  · intro h
    have he := h.add ((sparse_scale_zero.const_mul 2).add (screen_decay.const_mul 32))
    rw [mul_zero,mul_zero,add_zero,add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg (simple_nonneg (n+1)) (scale_pos (by omega)).le
    · filter_upwards [simple_le_hard] with n hn
      rw [← screen_ratio,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
      exact div_le_div_of_nonneg_right hn (scale_pos (by omega)).le

end Bernoulli
