module

public import Bernoulli.Sparse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction to the unweighted count

For nontrivial corank-one samples with a large support, at least a constant
fraction of positions can be deleted. Sparse directions have exponentially
smaller probability. This yields a second exact asymptotic criterion, without
a weight or a norm cutoff on the columns.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Finset Matrix Sum

/-- Expected number of admissible nonzero columns distinct from the old ones. -/
noncomputable def freshAvg (n : ℕ) : ℝ := avgCols (Fresh (ι := Fin n))

variable {n : ℕ} {A : Sample (Fin (n+1))}

theorem fitsAt_fresh_iff {v : Fin (n+1) → ℝ} (he : Exceptional A) (hc : corank A = 1)
    (hv : v ∈ nullSpace A) (hne : v ≠ 0) (i : Fin (n+1)) :
    FitsAt Fresh i A ↔ i ∈ supp v := by
  let e := moveFirst i
  have he' := (exceptional_relabel e A).mpr he
  have hc' : corank (relabel e A) = 1 := (corank_relabel _ _).trans hc
  rw [FitsAt, fitsFreshFirst_iff, and_iff_right he', core_invertible_iff hc'
    (mem_null_relabel e hv) (comp_ne_zero e hne), Function.comp_apply,
    mem_supp]
  rfl

theorem fitsAt_fresh_simple (i : Fin (n+1)) (h : FitsAt Fresh i A) :
    Exceptional A ∧ corank A = 1 := by
  rw [FitsAt, fitsFreshFirst_iff, exceptional_relabel] at h
  have hl := core_corank_le h.2
  rw [corank_relabel] at hl
  exact ⟨h.1,le_antisymm hl (corank_pos.mpr h.1.1)⟩

theorem fresh_count_exact {v : Fin (n+1) → ℝ} (he : Exceptional A) (hc : corank A = 1)
    (hv : v ∈ nullSpace A) (hne : v ≠ 0) :
    Nat.card {i // FitsAt Fresh i A} = #(supp v) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun i => fitsAt_fresh_iff he hc hv hne i))]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem freshAvg_lower_bound (n : ℕ) :
    (1/2 : ℝ)^(n+1) * freshAvg n ≤ simpleProb (n+1) := by
  rw [freshAvg, ← prob_fitsAt (Fresh (ι := Fin n)) (0 : Fin (n+1))]
  exact prob_mono fun _ => fitsAt_fresh_simple _

theorem dense_simple_le (n : ℕ) :
    prob (fun A : Sample (Fin (n+1)) =>
      (Exceptional A ∧ corank A = 1) ∧ ¬Sparse ((n+1)/128) A) ≤
      128 * ((1/2 : ℝ)^(n+1) * freshAvg n) := by
  let P := fun A : Sample (Fin (n+1)) =>
    (Exceptional A ∧ corank A = 1) ∧ ¬Sparse ((n+1)/128) A
  have h : (((n:ℝ)+1)/128) * prob P ≤ ∑ i : Fin (n+1), prob (FitsAt Fresh i) := by
    apply prob_mul_le_sum
    rintro A ⟨⟨he,hc⟩,hh⟩
    obtain ⟨v,hne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he.1
    rw [fresh_count_exact he hc hv hne]
    have hgt : (n+1)/128 < #(supp v) :=
      lt_of_not_ge fun h => hh ⟨he.2,v,hv,hne,h⟩
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<128)]
    exact_mod_cast (show n+1 ≤ #(supp v)*128 by omega)
  simp_rw [prob_fitsAt] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  change prob P ≤ _
  unfold freshAvg
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith only [h]

theorem simple_le_fresh (n : ℕ) :
    simpleProb (n+1) ≤ (9/20 : ℝ)^(n+1) + 128 * ((1/2 : ℝ)^(n+1) * freshAvg n) := by
  rw [simpleProb, prob_split _ (Sparse ((n+1)/128))]
  exact add_le_add ((prob_mono (fun _ h => h.2)).trans (sparse_exp (n+1))) (dense_simple_le n)

theorem sparse_scale_zero :
    Tendsto (fun n : ℕ => (9/20 : ℝ)^(n+1) / scale (n+1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (9/10 : ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    exact div_nonneg (by positivity) (scale_pos (by omega)).le
  · intro n
    rw [div_le_iff₀ (scale_pos (by omega : 0 < n+1)),scale]
    have h1 : 1 ≤ ((n+1:ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 n)
    calc
      _ = (9/10 : ℝ)^(n+1) * (1 * (1/2 : ℝ)^(n+1)) := by
        rw [one_mul,← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)

theorem fresh_ratio (n : ℕ) :
    (1/2 : ℝ)^(n+1) * freshAvg n / scale (n+1) = freshAvg n / ((n:ℝ)+1)^2 := by
  rw [scale,Nat.cast_add,Nat.cast_one]
  field_simp

theorem main_iff_fresh :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => freshAvg n / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
  rw [main_iff_simple, ← tendsto_add_atTop_iff_nat 1]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · exact fun n => div_nonneg (avgCols_nonneg _) (by positivity)
    · intro n
      dsimp only
      rw [← fresh_ratio]
      exact div_le_div_of_nonneg_right (freshAvg_lower_bound n) (scale_pos (by omega)).le
  · intro h
    have he := sparse_scale_zero.add (h.const_mul 128)
    rw [mul_zero,add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
    · exact fun n => div_nonneg (simple_nonneg (n+1)) (scale_pos (by omega)).le
    · intro n
      dsimp only
      rw [← fresh_ratio,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (simple_le_fresh n) (scale_pos (by omega)).le

end Bernoulli
