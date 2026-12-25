module

public import Bernoulli.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal decomposition and a bound on the bit matrix
-/

@[expose] public section

namespace Bernoulli.Bulk

open Matrix Finset Module

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
  {Q : Matrix I D ℝ}

theorem isometry_energy (h : Qᵀ * Q = 1) (v : D → ℝ) : energy (Q *ᵥ v) = energy v := by
  rw [← dot_self,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h,one_mulVec,dot_self]

theorem project_residual (h : Qᵀ * Q = 1) (x : I → ℝ) (v : D → ℝ) :
    (Q *ᵥ v) ⬝ᵥ (x - Q *ᵥ Qᵀ *ᵥ x) = 0 := by
  rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,mulVec_sub,mulVec_mulVec (Qᵀ *ᵥ x),
    h,one_mulVec,sub_self,zero_dotProduct]

theorem projected_energy (h : Qᵀ * Q = 1) (x : I → ℝ) :
    energy (Qᵀ *ᵥ x) ≤ energy x := by
  let v := Qᵀ *ᵥ x
  have hh := energy_orthogonal (project_residual h x v) 1
  rw [one_smul,sub_add_cancel,one_pow,one_mul,isometry_energy h] at hh
  exact le_trans (le_add_of_nonneg_left (energy_nonneg _)) hh.ge

theorem energy_sum_bound (x y : I → ℝ) :
    energy (x+y) ≤ 2 * energy x + 2 * energy y := by
  rw [energy,energy,energy,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.add_apply]
  linarith only [sq_nonneg (x i - y i)]

theorem energy_sub_bound (x y : I → ℝ) :
    energy (x-y) ≤ 2 * energy x + 2 * energy y := by
  rw [energy,energy,energy,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  linarith only [sq_nonneg (x i + y i)]

theorem bit_energy (x : I → Bool) : energy (colVec x) ≤ Fintype.card I := by
  have he (i : I) : colVec x i ^ 2 ≤ 1 := by cases h : x i <;> simp [h,colVec,bit]
  simpa [energy] using (sum_le_sum (s := univ) (fun i _ => he i))

theorem bits_energy (A : Sample I) (x : I → ℝ) :
    energy (bits A *ᵥ x) ≤ (Fintype.card I:ℝ)^2 * energy x := by
  have ht (i : I) : (bits A *ᵥ x) i ^ 2 ≤ Fintype.card I * energy x :=
    (dot_sq (colVec (row i A)) x).trans
      (mul_le_mul_of_nonneg_right (bit_energy _) (energy_nonneg _))
  refine le_trans (sum_le_sum (s := univ) (fun i _ => ht i)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc]

end Bernoulli.Bulk
