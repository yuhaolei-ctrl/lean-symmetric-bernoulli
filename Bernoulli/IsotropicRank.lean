module

public import Bernoulli.NormalGrid

/-!
# A large isotropic sublattice forces a rank drop

If U contains an s-dimensional isotropic lattice for the inverse
form then the original form on U-perp has rank at most n - 2s.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module

variable {I : Type} [Fintype I] {U V : Grid I} {B : Matrix I I ℝ}

noncomputable def normalForm (U : Grid I) (B : Matrix I I ℝ) :=
  restrictForm (realFrame (normalGrid U)) B

theorem normal_mono (h : V ≤ U) (B : Matrix I I ℝ) :
    (normalForm U B).rank ≤ (normalForm V B).rank := by
  obtain ⟨C,hC⟩ := factor_frame (finBasis ℤ U) (intFrame V)
    (fun j => h (finBasis ℤ V j).property)
  have he : realFrame V = realFrame U * C.map (Int.castRingHom ℝ) := by
    unfold realFrame
    rw [hC,Matrix.map_mul]
    rfl
  have hz : (realFrame V)ᵀ * realFrame (normalGrid U) = 0 := by
    rw [he,transpose_mul,Matrix.mul_assoc,normal_zero,Matrix.mul_zero]
  obtain ⟨D,hD⟩ := normal_factor V _ hz
  have hg : normalForm U B = Dᵀ * normalForm V B * D := by
    simp only [normalForm,restrictForm,hD,transpose_mul,Matrix.mul_assoc]
  rw [hg]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem isotropic_zero (h : Isotropic B V) :
    (realFrame V)ᵀ * (B * realFrame V) = 0 := by
  ext i j
  exact h _ (finBasis ℤ V i).property _ (finBasis ℤ V j).property

variable [DecidableEq I]

theorem normal_defect (hb : B.det ≠ 0) (h : Isotropic B⁻¹ V) :
    finrank ℤ V ≤ defect (normalForm V B) := by
  obtain ⟨C,hC⟩ := normal_factor V _ (isotropic_zero h)
  have hh : B * (realFrame (normalGrid V) * C) = realFrame V := by
    rw [← hC,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),Matrix.one_mul]
  have he : normalForm V B * C = 0 := by
    have ht := congrArg Matrix.transpose (normal_zero V)
    rw [transpose_mul,transpose_transpose,transpose_zero] at ht
    rw [normalForm,restrictForm,Matrix.mul_assoc,Matrix.mul_assoc,hh,ht]
  have hr : finrank ℤ V ≤ C.rank := by
    refine (realFrame_rank V).symm.le.trans ?_
    rw [← hh]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_right _ _)
  have hl := rank_add_rank_le_card_of_mul_eq_zero he
  have hm := rank_defect (normalForm V B)
  omega

theorem normal_drop (hb : B.det ≠ 0) (h : Isotropic B⁻¹ V) (hv : V ≤ U) :
    (normalForm U B).rank + 2 * finrank ℤ V ≤ Fintype.card I := by
  have hh := normal_defect hb h
  have hr := normal_mono hv B
  have hk := rank_defect (normalForm V B)
  rw [Fintype.card_fin] at hk
  have := normal_rank V
  omega

end Bernoulli.Parity
