module

public import Bernoulli.GridSplit

/-!
# Rank and determinant under adjoining a vector to an integer basis
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D : Type} [Fintype D] {L : Grid I}

theorem basis_of_frame (B : Matrix I D ℤ) (hi : Function.Injective B.mulVec)
    (hr : LinearMap.range B.mulVecLin = L) :
    ∃ e : Basis D ℤ L, frame e = B := by
  classical
  subst L
  let g := LinearEquiv.ofInjective B.mulVecLin hi
  refine ⟨(Pi.basisFun ℤ D).map g,?_⟩
  ext i j
  rw [frame,Matrix.of_apply,Basis.map_apply,Pi.basisFun_apply]
  exact congrFun (Matrix.mulVec_single_one B j) i

variable [Fintype I] [DecidableEq D] {v : I → ℤ}

theorem grow_formula (e : Basis D ℤ L)
    (f : (I → ℤ) →ₗ[ℤ] ℤ) (h : L ≤ LinearMap.ker f) (hv : f v ≠ 0) :
    finrank ℤ (grow L v) = finrank ℤ L + 1 ∧
    sqvol (grow L v) = ((extendCol (frame e) v)ᵀ * extendCol (frame e) v).det := by
  obtain ⟨b,hb⟩ := basis_of_frame _ (grow_injective e f h hv) (grow_image e)
  constructor
  · rw [finrank_eq_card_basis b,finrank_eq_card_basis e,Fintype.card_sum,Fintype.card_unit]
  · rw [← hb,frame_sqvol]

theorem real_frame_det (e : Basis D ℤ L) :
    let A := (frame e).map (Int.castRingHom ℝ)
    (Aᵀ * A).det = (sqvol L:ℝ) := by
  rw [← frame_sqvol e]
  exact (RingHom.map_det (Int.castRingHom ℝ) ((frame e)ᵀ * frame e) |>.trans
    (congrArg Matrix.det (Matrix.map_mul (f := Int.castRingHom ℝ)))).symm

theorem real_grow_det (e : Basis D ℤ L)
    (f : (I → ℤ) →ₗ[ℤ] ℤ) (h : L ≤ LinearMap.ker f) (hv : f v ≠ 0) :
    let A := extendCol ((frame e).map (Int.castRingHom ℝ)) (realVec v)
    (Aᵀ * A).det = (sqvol (grow L v):ℝ) := by
  let B := extendCol (frame e) v
  have he : B.map (Int.castRingHom ℝ) =
      extendCol ((frame e).map (Int.castRingHom ℝ)) (realVec v) := by
    ext i j
    cases j <;> rfl
  rw [← he,(grow_formula e f h hv).2]
  change _ = (Int.castRingHom ℝ) (Bᵀ * B).det
  rw [RingHom.map_det]
  change _ = ((Bᵀ * B).map (Int.castRingHom ℝ)).det
  rw [Matrix.map_mul]
  rfl

omit [Fintype D] [Fintype I] [DecidableEq D] in
theorem frame_factor {U : Grid I} (h : L ≤ U) (e : Basis D ℤ L)
    {E : Type} [Fintype E] (b : Basis E ℤ U) :
    ∃ C : Matrix E D ℝ, (frame e).map (Int.castRingHom ℝ) =
      (frame b).map (Int.castRingHom ℝ) * C := by
  obtain ⟨C,hC⟩ := factor_frame b (frame e) (fun j => h (e j).property)
  exact ⟨C.map (Int.castRingHom ℝ),by rw [hC,Matrix.map_mul]⟩

end Bernoulli.Parity
