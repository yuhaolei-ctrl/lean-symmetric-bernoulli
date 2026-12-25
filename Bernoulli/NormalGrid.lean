module

public import Bernoulli.Encode

/-!
# Integral frames for orthogonal complements

Rank-nullity over the integers gives the required lower bound on
dimension. Orthogonality over the reals gives the reverse bound.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D : Type} [Fintype I] [Fintype D] (U : Grid I)

noncomputable def intFrame := frame (finBasis ℤ U)

noncomputable def realFrame := (intFrame U).map (Int.castRingHom ℝ)

noncomputable def normalGrid := LinearMap.ker (intFrame U)ᵀ.mulVecLin

theorem realFrame_injective : Function.Injective (realFrame U).mulVec :=
  real_injective (frame_injective _)

theorem realFrame_rank : (realFrame U).rank = finrank ℤ U :=
  (LinearMap.finrank_range_of_inj (f := (realFrame U).mulVecLin)
    (realFrame_injective U)).trans ((finrank_pi _).trans (Fintype.card_fin _))

theorem normal_zero : (realFrame U)ᵀ * realFrame (normalGrid U) = 0 := by
  have he : (intFrame U)ᵀ * intFrame (normalGrid U) = 0 := by
    ext i j
    have hh : (intFrame U)ᵀ *ᵥ (intFrame (normalGrid U)).col j = 0 :=
      (finBasis ℤ (normalGrid U) j).property
    exact congrFun hh i
  have hh := congrArg (fun A => A.map (Int.castRingHom ℝ)) he
  rw [Matrix.map_mul,Matrix.map_zero _ (map_zero _)] at hh
  exact hh

theorem normal_rank : finrank ℤ U + finrank ℤ (normalGrid U) = Fintype.card I := by
  have hh := rank_add_rank_le_card_of_mul_eq_zero (normal_zero U)
  rw [rank_transpose,realFrame_rank,realFrame_rank] at hh
  apply le_antisymm hh
  have he : (intFrame U)ᵀ.rank + finrank ℤ (normalGrid U) = Fintype.card I :=
    (intFrame U)ᵀ.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi ℤ)
  have hm := (intFrame U)ᵀ.rank_le_card_height
  rw [Fintype.card_fin] at hm
  omega

theorem normal_range :
    LinearMap.range (realFrame (normalGrid U)).mulVecLin =
      LinearMap.ker (realFrame U)ᵀ.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      mulVec_mulVec,normal_zero,zero_mulVec]
  have he : (realFrame U)ᵀ.rank + finrank ℝ (LinearMap.ker (realFrame U)ᵀ.mulVecLin) =
      Fintype.card I :=
    (realFrame U)ᵀ.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi ℝ)
  change (realFrame _).rank = _
  rw [rank_transpose,realFrame_rank] at he
  rw [realFrame_rank]
  exact Nat.add_left_cancel ((normal_rank U).trans he.symm)

omit [Fintype D] in
theorem normal_factor (Y : Matrix I D ℝ) (hy : (realFrame U)ᵀ * Y = 0) :
    ∃ C, Y = realFrame (normalGrid U) * C := by
  have hh (j : D) : Y.col j ∈ LinearMap.range (realFrame (normalGrid U)).mulVecLin := by
    rw [normal_range,LinearMap.mem_ker]
    funext i
    exact congrArg (fun M => M i j) hy
  choose c hc using fun j => LinearMap.mem_range.mp (hh j)
  refine ⟨Matrix.of (fun i j => c j i),?_⟩
  ext i j
  exact (congrFun (hc j) i).symm

end Bernoulli.Parity
