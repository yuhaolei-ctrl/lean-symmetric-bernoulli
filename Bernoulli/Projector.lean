module

public import Bernoulli.PairTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A coordinate carrying at least the average diagonal of a projection
-/

@[expose] public section

namespace Bernoulli.Bulk

open Module Matrix Finset

abbrev Space (I : Type) := Submodule ℝ (I → ℝ)

variable {I : Type} [Fintype I] {V : Space I} {a : ℝ}

theorem dot_sq (v w : I → ℝ) : (v ⬝ᵥ w)^2 ≤ energy v * energy w :=
  Finset.sum_mul_sq_le_sq_mul_sq univ v w

theorem dot_self (v : I → ℝ) : v ⬝ᵥ v = energy v := by
  simp only [energy,sq,dotProduct]

theorem isometry (V : Space I) :
    ∃ Q : Matrix I (Fin (finrank ℝ V)) ℝ, Qᵀ * Q = 1 ∧
      (∀ c, Q *ᵥ c ∈ V) ∧ (∀ x ∈ V, ∃ c, Q *ᵥ c = x) := by
  classical
  let e := finBasis ℝ V
  let X := Matrix.of (fun i j => (e j).val i)
  have hf (c) : X *ᵥ c = (e.equivFun.symm c).val := by
    rw [e.equivFun_symm_apply]
    ext i
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,mulVec,dotProduct,X,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hi : Function.Injective X.mulVec := by
    intro c d h
    rw [hf,hf] at h
    exact e.equivFun.symm.injective (Subtype.ext h)
  have hg : (Xᵀ * X).det ≠ 0 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    apply ne_of_gt
    apply Matrix.PosDef.det_pos
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_self X)
    intro z hz
    have h1 : X *ᵥ z ≠ 0 := fun he => hz (hi (he.trans (mulVec_zero _).symm))
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star,star_trivial,dot_self]
    exact energy_pos h1
  obtain ⟨A,hA⟩ := Parity.gram_root X
  have ha : A.det ≠ 0 := by
    rw [← hA,Matrix.det_mul,det_transpose] at hg
    exact right_ne_zero_of_mul hg
  have h := isUnit_iff_ne_zero.mpr ha
  refine ⟨X * A⁻¹,?_,?_,?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ X,← hA,
      Matrix.mul_assoc Aᵀ A (A⁻¹),Matrix.mul_nonsing_inv A h,Matrix.mul_one,
      ← transpose_mul,Matrix.mul_nonsing_inv A h,transpose_one]
  · intro c
    rw [← mulVec_mulVec,hf]
    exact Subtype.property _
  · intro x hx
    refine ⟨A *ᵥ (e.equivFun ⟨x,hx⟩),?_⟩
    rw [mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul A h,Matrix.mul_one,
      hf,LinearEquiv.symm_apply_apply]

theorem projector (V : Space I) :
    ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P * P = P ∧ (∀ i, P.col i ∈ V) ∧
      P.trace = (finrank ℝ V:ℝ) := by
  classical
  obtain ⟨Q,hQ,hm,_⟩ := isometry V
  refine ⟨Q * Qᵀ,?_,?_,?_,?_⟩
  · rw [transpose_mul,transpose_transpose]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,hQ,Matrix.one_mul]
  · intro i
    rw [← Matrix.mulVec_single_one,← mulVec_mulVec]
    exact hm _
  · rw [trace_mul_comm,hQ,trace_one,Fintype.card_fin]

theorem leverage (hd : (Fintype.card I:ℝ) * a ≤ finrank ℝ V)
    (hv : 0 < finrank ℝ V) :
    ∃ (i : I) (v : I → ℝ), v ∈ V ∧ energy v = v i ∧ a ≤ v i := by
  have hh := V.finrank_le
  rw [finrank_pi] at hh
  have : Nonempty I := Fintype.card_pos_iff.mp (hv.trans_le hh)
  obtain ⟨P,hs,he,hc,ht⟩ := projector V
  have hsum : ∑ _ : I, a ≤ ∑ i, P i i := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact hd.trans_eq ht.symm
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  have hp : energy (P.col i) = P i i := by
    rw [← dot_self]
    change (Pᵀ * P) i i = _
    rw [hs,he]
  exact ⟨i,P.col i,hc i,hp,hi⟩

end Bernoulli.Bulk
