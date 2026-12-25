module

public import Bernoulli.LargePrime
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# An equivalent criterion supported on prime-square divisibility
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Finset

noncomputable def largeAvg (n : ℕ) : ℝ := avgCols (LargeFresh (n := n))

theorem largeAvg_lower_bound (n : ℕ) :
    (1/2 : ℝ)^(n+1) * largeAvg n ≤ simpleProb (n+1) := by
  rw [largeAvg, ← prob_fitsAt (LargeFresh (n := n)) (0 : Fin (n+1))]
  exact prob_mono fun A h => fitsAt_fresh_simple _ ((fitsAt_large A _).mp h).1

theorem rough_simple_le (n : ℕ) :
    prob (fun A : Sample (Fin (n+1)) =>
      (Exceptional A ∧ corank A = 1) ∧ ¬MostlySmooth A) ≤
      16 * ((1/2 : ℝ)^(n+1) * largeAvg n) := by
  let P := fun A : Sample (Fin (n+1)) =>
    (Exceptional A ∧ corank A = 1) ∧ ¬MostlySmooth A
  have h : (((n:ℝ)+1)/16) * prob P ≤ ∑ i : Fin (n+1), prob (FitsAt LargeFresh i) := by
    apply prob_mul_le_sum
    rintro A ⟨⟨he,hc⟩,hh⟩
    obtain ⟨u,_,hu,_,_⟩ := integral_adjugate hc
    have hgt : n+1 < 16*#(unusual u) :=
      lt_of_not_ge fun h => hh ⟨he.2,u,hu,h⟩
    have hi : #(unusual u) ≤ Nat.card {i // FitsAt LargeFresh i A} := by
      rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective
        (fun i => ⟨i.1,unusual_large he hc hu i.2⟩)
        (fun _ _ e => Subtype.ext (congrArg (fun z : {i // FitsAt LargeFresh i A} => z.val) e))
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    exact_mod_cast (show n+1 ≤ Nat.card {i // FitsAt LargeFresh i A} * 16 by omega)
  simp_rw [prob_fitsAt] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  change prob P ≤ _
  unfold largeAvg
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith only [h]

theorem simple_le_large :
    ∀ᶠ n : ℕ in atTop,
    simpleProb (n+1) ≤ 2 * (9/20 : ℝ)^(n+1) + 16 * ((1/2 : ℝ)^(n+1) * largeAvg n) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually mostly_smooth_eventual] with n hn
  rw [simpleProb, prob_split _ MostlySmooth]
  refine add_le_add ((prob_mono (fun _ h => h.2)).trans (hn.trans ?_)) (rough_simple_le n)
  rw [two_mul]
  exact add_le_add le_rfl (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem large_ratio (n : ℕ) :
    (1/2 : ℝ)^(n+1) * largeAvg n / scale (n+1) = largeAvg n / ((n:ℝ)+1)^2 := by
  rw [scale,Nat.cast_add,Nat.cast_one]
  field_simp

theorem main_iff_large :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => largeAvg n / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
  rw [main_iff_simple, ← tendsto_add_atTop_iff_nat 1]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · exact fun n => div_nonneg (avgCols_nonneg _) (by positivity)
    · intro n
      dsimp only
      rw [← large_ratio]
      exact div_le_div_of_nonneg_right (largeAvg_lower_bound n) (scale_pos (by omega)).le
  · intro h
    have he := (sparse_scale_zero.const_mul 2).add (h.const_mul 16)
    rw [mul_zero,mul_zero,add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg (simple_nonneg (n+1)) (scale_pos (by omega)).le
    · filter_upwards [simple_le_large] with n hn
      rw [← large_ratio,← mul_div_assoc,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right hn (scale_pos (by omega)).le

end Bernoulli
