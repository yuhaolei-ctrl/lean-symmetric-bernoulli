module

public import Bernoulli.Pivot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pivot weights

Each successful deletion gets the squared mass of its coordinate in the
unit kernel vector. Summing over coordinates gives precisely the indicator
of a nontrivial corank-one singularity, without any lower bound on the
number or size of the nonzero coordinates.
-/

@[expose] public section

namespace Bernoulli

open Sum Matrix Finset

/-- Squared Euclidean norm, in the original coordinates. -/
def energy {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Reciprocal of the squared length of the kernel vector normalized
to have new coordinate 1. -/
noncomputable def colWeight {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) (x : ι → Bool) : ℝ :=
  1 / (1 + energy (solveCol B x))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem energy_nonneg (v : ι → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_pos {v : ι → ℝ} (h : v ≠ 0) : 0 < energy v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! e
    exact h (funext e)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩

theorem energy_comp (v : ι → ℝ) (e : κ ≃ ι) : energy (v ∘ e) = energy v :=
  Equiv.sum_comp e (fun i => v i ^ 2)

theorem energy_smul (c : ℝ) (v : ι → ℝ) : energy (c • v) = c^2 * energy v := by
  simp [energy, mul_pow, mul_sum]

theorem energy_split (v : Unit ⊕ ι → ℝ) :
    energy v = v (inl ())^2 + energy (tailVec v) := by
  unfold energy
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

variable [DecidableEq ι]

theorem colWeight_pos (B : Sample ι) (x : ι → Bool) : 0 < colWeight B x :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _))

theorem colWeight_le_one (B : Sample ι) (x : ι → Bool) : colWeight B x ≤ 1 := by
  rw [colWeight]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (le_add_of_nonneg_right (energy_nonneg _)) |>.trans_eq (by norm_num)

theorem energy_pivot {A : Sample (Unit ⊕ ι)} {z : Unit ⊕ ι → ℝ}
    (hB : ¬BitSingular (core A)) (hz : z ∈ nullSpace A) :
    energy z = z (inl ())^2 * (1 + energy (solveCol (core A) (cross (headRow A)))) := by
  rw [energy_split, tail_eq_solve hB hz, energy_smul, neg_sq, mul_add, mul_one]

/-- Weight assigned when the first position is deleted. -/
noncomputable def pivotWeight (A : Sample (Unit ⊕ ι)) : ℝ :=
  ind (FitsFirst Fresh A) * colWeight (core A) (cross (headRow A))

theorem pivotWeight_eq {A : Sample (Unit ⊕ ι)} {z : Unit ⊕ ι → ℝ}
    (he : Exceptional A) (hc : corank A = 1) (hz : z ∈ nullSpace A) (hne : z ≠ 0) :
    pivotWeight A = z (inl ())^2 / energy z := by
  rw [pivotWeight, fitsFreshFirst_iff, and_iff_right he, core_invertible_iff hc hz hne]
  by_cases h : z (inl ()) ≠ 0
  · have hB := (core_invertible_iff hc hz hne).mpr h
    rw [ind_of_true h, one_mul, energy_pivot hB hz, colWeight]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 h), mul_one]
  · rw [ind_of_false h, zero_mul, not_ne_iff.mp h, zero_pow (by decide : 2 ≠ 0), zero_div]

theorem pivotWeight_zero {A : Sample (Unit ⊕ ι)}
    (h : ¬(Exceptional A ∧ corank A = 1)) : pivotWeight A = 0 := by
  have hf : ¬FitsFirst Fresh A := by
    rw [fitsFreshFirst_iff]
    rintro ⟨he,hc⟩
    apply h
    exact ⟨he,le_antisymm (core_corank_le hc) (corank_pos.mpr he.1)⟩
  rw [pivotWeight, ind_of_false hf, zero_mul]

variable {n : ℕ}

/-- The weight at a specified deletion index of a labelled matrix. -/
noncomputable def weightAt (i : Fin (n+1)) (A : Sample (Fin (n+1))) : ℝ :=
  pivotWeight (relabel (moveFirst i) A)

theorem weightAt_eq {A : Sample (Fin (n+1))} {v : Fin (n+1) → ℝ}
    (he : Exceptional A) (hc : corank A = 1) (hv : v ∈ nullSpace A) (hne : v ≠ 0)
    (i : Fin (n+1)) : weightAt i A = v i ^ 2 / energy v := by
  have he' := (exceptional_relabel (moveFirst i) A).mpr he
  have hc' : corank (relabel (moveFirst i) A) = 1 := (corank_relabel _ _).trans hc
  rw [weightAt, pivotWeight_eq he' hc' (mem_null_relabel _ hv) (comp_ne_zero _ hne),
    energy_comp, Function.comp_apply, moveFirst_inl]

theorem sum_weightAt (A : Sample (Fin (n+1))) :
    ∑ i, weightAt i A = ind (Exceptional A ∧ corank A = 1) := by
  by_cases h : Exceptional A ∧ corank A = 1
  · obtain ⟨v,hne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h.1.1
    simp_rw [weightAt_eq h.1 h.2 hv hne]
    rw [ind_of_true h]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (energy_pos hne).ne'
  · rw [ind_of_false h]
    apply sum_eq_zero
    intro i _
    exact pivotWeight_zero (by rwa [exceptional_relabel, corank_relabel])

end Bernoulli
