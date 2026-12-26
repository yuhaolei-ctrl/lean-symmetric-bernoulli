module

public import Bernoulli.ExtensionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A basis matrix for a full integer grid
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

def Full (G : Parity.Grid I) := ∃ m : ℕ, 0 < m ∧ ∀ y, (m:ℤ) • y ∈ G

theorem Chart.full (C : Chart A h) : Full (grid C.R) :=
  ⟨h,C.pos,C.hits⟩

omit [Fintype I] [DecidableEq I] in
theorem annihilate (h : 0 < Index G) (v : I → ℤ) : (Index G:ℤ) • v ∈ G := by
  have : Finite ((I → ℤ) ⧸ G) := Nat.finite_of_card_ne_zero h.ne'
  apply (Quotient.mk_eq_zero _).mp
  change G.mkQ ((Index G:ℤ) • v) = 0
  rw [map_smul,natCast_zsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)

omit [DecidableEq I] in
theorem Full.dimension (h : Full G) : finrank ℤ G = Fintype.card I := by
  obtain ⟨m,hm,he⟩ := h
  let f : (I → ℤ) →ₗ[ℤ] G := ((m:ℤ) • (LinearMap.id : (I → ℤ) →ₗ[ℤ] (I → ℤ))).codRestrict G he
  have hi : Function.Injective f := by
    intro x y h
    exact funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne')
      (congrFun (congrArg Subtype.val h) i)
  rw [← finrank_pi ℤ]
  exact le_antisymm G.finrank_le (LinearMap.finrank_le_finrank_of_injective hi)

theorem Full.basis (h : Full G) : ∃ R : Mat I, R.det ≠ 0 ∧ grid R = G := by
  let e := (finBasisOfFinrankEq ℤ G h.dimension).reindex (Fintype.equivFin I).symm
  refine ⟨(frame e)ᵀ,?_,?_⟩
  · rw [det_transpose]
    intro he
    obtain ⟨v,hv,hs⟩ := exists_mulVec_eq_zero_iff.mpr he
    exact hv (frame_injective e (hs.trans (mulVec_zero _).symm))
  rw [grid,transpose_transpose]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [toLin'_apply,frame_mul]
    exact Subtype.property _
  intro v hv
  exact ⟨_,frame_apply e ⟨v,hv⟩⟩

theorem grid_index (hr : R.det ≠ 0) : R.det.natAbs = Index (grid R) := by
  exact (congrArg Int.natAbs (det_transpose R).symm).trans
    (det_index (M := Rᵀ) (by rwa [det_transpose]))

theorem Full.finite_index (h : Full G) : 0 < Index G := by
  classical
  obtain ⟨R,hr,rfl⟩ := h.basis
  rw [← grid_index hr]
  exact Int.natAbs_pos.mpr hr

theorem grid_le_factor (h : grid S ≤ grid R) : ∃ U, S = U * R := by
  have he (i : I) : ∃ x, Rᵀ *ᵥ x = Sᵀ.col i :=
    h (show Sᵀ.col i ∈ grid S from ⟨_,mulVec_single_one Sᵀ i⟩)
  choose u hu using he
  let V := Matrix.of fun i j => u j i
  have ht : Sᵀ = Rᵀ * V := by
    ext i j
    exact (congrFun (hu j) i).symm
  exact ⟨Vᵀ,by simpa only [transpose_transpose,transpose_mul] using congrArg Matrix.transpose ht⟩

end Bernoulli.Frame
