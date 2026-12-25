module

public import Bernoulli.Minor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Reduction to cores with a large square in their determinant

The loss is exponentially small even before dividing the weighted count
by the dimension. No assertion on the distribution of the determinant
itself is required for this reduction.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Finset Sum

/-- Mean weight at short pivots, restricted to the specified square divisibility. -/
noncomputable def deepAvg (n : ℕ) : ℝ :=
  mean (fun B : Sample (Fin n) => ind (DeepSquare B) * shortCols B)

variable {n : ℕ}

theorem shortCols_nonneg (B : Sample (Fin n)) : 0 ≤ shortCols B :=
  sum_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg (ind_nonneg _) (colWeight_pos _ _).le) (ind_nonneg _))

theorem deepAvg_nonneg (n : ℕ) : 0 ≤ deepAvg n :=
  mean_nonneg (fun B => mul_nonneg (ind_nonneg _) (shortCols_nonneg B))

theorem deepAvg_le (n : ℕ) : deepAvg n ≤ shortAvg n :=
  mean_mono (fun B => mul_le_of_le_one_left (shortCols_nonneg B) (ind_le _))

theorem deep_pivot_bound (i : Fin (n+1)) (A : Sample (Fin (n+1))) :
    shortPivot (relabel (moveFirst i) A) ≤
      ind (DeepSquare (minorAt i A)) * shortPivot (relabel (moveFirst i) A) +
        ind (¬TrivialRows A ∧ LowKernel (exponentialHeight (n+1)) A) := by
  by_cases hd : DeepSquare (minorAt i A)
  · rw [ind_of_true hd,one_mul]
    exact le_add_of_nonneg_right (ind_nonneg _)
  rw [ind_of_false hd,zero_mul,zero_add,shortPivot,pivotWeight]
  by_cases hf : FitsFirst Fresh (relabel (moveFirst i) A)
  · rw [ind_of_true hf,one_mul]
    rw [fitsFreshFirst_iff,exceptional_relabel] at hf
    by_cases hs : Short (core (relabel (moveFirst i) A))
        (cross (headRow (relabel (moveFirst i) A)))
    · have hl : LowKernel (exponentialHeight (n+1)) A :=
        by_contra fun h => hd (short_forces_square i hf.1 h hf.2 hs)
      rw [ind_of_true hs,mul_one,
        ind_of_true (show ¬TrivialRows A ∧ LowKernel (exponentialHeight (n+1)) A from ⟨hf.1.2,hl⟩)]
      exact colWeight_le_one _ _
    · rw [ind_of_false hs,mul_zero]
      exact ind_nonneg _
  · rw [ind_of_false hf,zero_mul,zero_mul]
    exact ind_nonneg _

theorem mean_deep_pivot (i : Fin (n+1)) :
    mean (fun A => ind (DeepSquare (minorAt i A)) * shortPivot (relabel (moveFirst i) A)) =
      (1/2 : ℝ)^(n+1) * deepAvg n := by
  let E := (relabel (moveFirst i)).trans (borderEquiv (Fin n))
  let f := fun (B : Sample (Fin n)) u => ind (DeepSquare B) * shortPivot (border B u)
  rw [mean_equiv E (g := fun p => f p.1 p.2) (fun A => by
    change _ = ind (DeepSquare (minorAt i A)) * shortPivot
      (border (core (relabel (moveFirst i) A)) (row (inl ()) (relabel (moveFirst i) A)))
    rw [border_core]),mean_prod f]
  have h : ∀ B, mean (f B) = (1/2 : ℝ)^(n+1) * (ind (DeepSquare B) * shortCols B) := by
    intro B
    dsimp only [f]
    rw [mean_const_mul, mean_shortPivot,Fintype.card_fin,mul_left_comm]
  simp_rw [h]
  exact mean_const_mul _ _

theorem short_deep_finite (n : ℕ) :
    (1/2 : ℝ)^(n+1) * shortAvg n ≤ (1/2 : ℝ)^(n+1) * deepAvg n +
      prob (fun A : Sample (Fin (n+1)) => ¬TrivialRows A ∧ LowKernel (exponentialHeight (n+1)) A) := by
  let i : Fin (n+1) := 0
  have h := mean_mono (deep_pivot_bound i)
  rw [mean_add, mean_deep_pivot, ← prob_eq_mean,
    mean_equiv (relabel (moveFirst i)) (g := shortPivot) (fun _ => rfl),
    mean_short_first] at h
  exact h

theorem short_deep_gap :
    ∀ᶠ n in atTop, shortAvg n ≤ deepAvg n + (9/10 : ℝ)^(n+1) + (1/2 : ℝ)^(n+1) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually low_kernel_linear] with n hn
  apply le_of_mul_le_mul_left _ (show 0 < (1/2 : ℝ)^(n+1) by positivity)
  rw [mul_add,mul_add,← mul_pow,← mul_pow,add_assoc]
  norm_num
  exact (short_deep_finite n).trans (add_le_add le_rfl hn)

theorem main_iff_deep :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => deepAvg n / ((n:ℝ)+1)) atTop (𝓝 0) := by
  rw [main_iff_short]
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => div_nonneg (deepAvg_nonneg n) (by positivity))
      (fun n => div_le_div_of_nonneg_right (deepAvg_le n) (by positivity))
  · intro h
    have hl : Tendsto (fun n : ℕ => (9/10 : ℝ)^(n+1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
    have hr : Tendsto (fun n : ℕ => (1/2 : ℝ)^(n+1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))
    have ht := (h.add hl).add hr
    rw [add_zero,add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun n => div_nonneg (shortAvg_nonneg n) (by positivity))) ?_
    filter_upwards [short_deep_gap] with n hn
    refine (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
    rw [add_div,add_div]
    have hone : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact add_le_add (add_le_add le_rfl (div_le_self (by positivity) hone))
      (div_le_self (by positivity) hone)

end Bernoulli
