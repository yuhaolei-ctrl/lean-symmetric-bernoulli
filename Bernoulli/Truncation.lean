module

public import Bernoulli.WeightedCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic cutoff on inverse images

Discarding all coordinates of normalized weight below `1/(2(n+1))` removes
at most half of the mass. This makes a fixed length cutoff legitimate
without assuming any delocalization theorem.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Finset Sum

/-- A column whose normalized kernel vector has squared length at most
twice the ambient dimension. -/
def Short {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) (x : ι → Bool) : Prop :=
  1 + energy (solveCol B x) ≤ 2 * ((Fintype.card ι : ℝ)+1)

/-- Weighted count truncated at squared length twice the ambient dimension. -/
noncomputable def shortCols {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) : ℝ :=
  ∑ x : ι → Bool, ind (Admissible Fresh B x) * colWeight B x * ind (Short B x)

/-- Mean of the truncated weighted count. -/
noncomputable def shortAvg (n : ℕ) : ℝ := mean (shortCols (ι := Fin n))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shortAvg_nonneg (n : ℕ) : 0 ≤ shortAvg n :=
  mean_nonneg (fun _ => sum_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg (ind_nonneg _) (colWeight_pos _ _).le) (ind_nonneg _)))

theorem shortAvg_le (n : ℕ) : shortAvg n ≤ weightedAvg n := by
  apply mean_mono
  intro B
  apply sum_le_sum
  intro x _
  exact mul_le_of_le_one_right (mul_nonneg (ind_nonneg _) (colWeight_pos _ _).le) (ind_le _)

/-- Weight retained at the first coordinate. -/
noncomputable def shortPivot (A : Sample (Unit ⊕ ι)) : ℝ :=
  pivotWeight A * ind (Short (core A) (cross (headRow A)))

theorem shortCols_eq (B : Sample ι) :
    ∑ u, shortPivot (border B u) = shortCols B := by
  simp only [shortPivot,pivotWeight,FitsFirst,headRow,core_border,row_border,shortCols,mul_assoc]
  exact sum_ind_equiv (fitsEquiv Fresh B) _ _ (fun _ => rfl)

theorem mean_shortPivot (B : Sample ι) :
    mean (fun u => shortPivot (border B u)) = (1/2 : ℝ)^(Fintype.card ι+1) * shortCols B := by
  rw [mean, shortCols_eq, Nat.card_fun, Nat.card_eq_fintype_card (α := Unit ⊕ ι)]
  simp only [Fintype.card_sum, Fintype.card_unit, add_comm 1 (Fintype.card ι),
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, one_pow, one_div, div_eq_inv_mul]

theorem short_inequality (A : Sample (Unit ⊕ ι)) :
    pivotWeight A ≤ shortPivot A +
      1/(2*((Fintype.card ι:ℝ)+1)) * ind (Exceptional A ∧ corank A = 1) := by
  rw [shortPivot]
  by_cases he : Exceptional A ∧ corank A = 1
  · rw [ind_of_true he, mul_one]
    by_cases hs : Short (core A) (cross (headRow A))
    · rw [ind_of_true hs, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ind_of_false hs, mul_zero, zero_add, pivotWeight]
      refine (mul_le_of_le_one_left (colWeight_pos _ _).le (ind_le _)).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (le_of_not_ge hs)
  · rw [ind_of_false he, pivotWeight_zero he, zero_mul, mul_zero, add_zero]

theorem mean_short_first (n : ℕ) :
    mean (shortPivot (ι := Fin n)) = (1/2 : ℝ)^(n+1) * shortAvg n := by
  rw [mean_equiv (borderEquiv (Fin n)) (f := shortPivot)
    (g := fun p => shortPivot (border p.1 p.2)) (fun A => by
      change shortPivot A = shortPivot (border (core A) (row (inl ()) A))
      rw [border_core]), mean_prod (fun B u => shortPivot (border B u))]
  simp_rw [mean_shortPivot, Fintype.card_fin]
  exact mean_const_mul _ _

theorem weightedAvg_le_twice_short (n : ℕ) :
    weightedAvg n ≤ 2 * shortAvg n := by
  let e := relabel (moveFirst (0 : Fin (n+1)))
  have h1 : mean (pivotWeight (ι := Fin n)) =
      (1/2 : ℝ)^(n+1) * weightedAvg n := by
    exact (mean_equiv e (f := weightAt 0) (g := pivotWeight)
      (fun _ => rfl)).symm.trans (mean_weightAt 0)
  have h2 : mean (fun A : Sample (Unit ⊕ Fin n) => ind (Exceptional A ∧ corank A = 1)) =
      simpleProb (n+1) := by
    rw [← prob_eq_mean]
    symm
    exact prob_equiv e (P := fun A => Exceptional A ∧ corank A = 1)
      (fun A => by rw [show e A = relabel (moveFirst 0) A from rfl,
        exceptional_relabel,corank_relabel])
  have hw := mean_mono (short_inequality (ι := Fin n))
  rw [h1,mean_add,mean_short_first,mean_const_mul,h2,simple_weighted_formula,Fintype.card_fin] at hw
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have he : 1/(2*((n:ℝ)+1)) * (((n:ℝ)+1) * (1/2 : ℝ)^(n+1) * weightedAvg n) =
      ((1/2 : ℝ)^(n+1) * weightedAvg n) / 2 := by field_simp
  rw [he] at hw
  apply le_of_mul_le_mul_left _ (show 0 < (1/2 : ℝ)^(n+1) by positivity)
  linarith only [hw]

theorem main_iff_short :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => shortAvg n / ((n:ℝ)+1)) atTop (𝓝 0) := by
  rw [main_iff_weighted]
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => div_nonneg (shortAvg_nonneg n) (by positivity))
      (fun n => div_le_div_of_nonneg_right (shortAvg_le n) (by positivity))
  · intro h
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => div_nonneg (weightedAvg_nonneg n) (by positivity))
      (fun n => by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (weightedAvg_le_twice_short n) (by positivity))

end Bernoulli
