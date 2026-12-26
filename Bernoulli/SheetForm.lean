module

public import Bernoulli.DualSheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integral Gram matrix in the basis of the real lattice
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

theorem inv_col_mem (hr : R.det ≠ 0) (i : I) : ((over R)⁻¹).col i ∈ sheet (grid R) := by
  rw [sheet_grid]
  refine ⟨Pi.single i 1,?_⟩
  rw [← mulVec_single_one,mulVec_mulVec,mul_nonsing_inv _ (over_unit hr),one_mulVec]
  funext j
  simp [realVec,Pi.single_apply]

omit [DecidableEq I] in
theorem gram_int {V : Matrix I I ℝ} (hm : Mutual A L) (hv : ∀ i, V.col i ∈ L) :
    ∃ D : Mat I, over D = Vᵀ * over A * V := by
  have he (i j : I) : Whole ((Vᵀ * over A * V) i j) := by
    rw [← col_form]
    exact hm _ (hv i) _ (hv j)
  choose d hd using he
  exact ⟨Matrix.of d,by ext i j; exact hd i j⟩

omit [DecidableEq I] in
theorem gram_symm (hs : Aᵀ = A) {V : Matrix I I ℝ} (hg : over S = Vᵀ * over A * V) :
    Sᵀ = S := by
  apply over_inj
  rw [over_transpose,hg,transpose_mul,transpose_mul,transpose_transpose,← over_transpose,hs,
    Matrix.mul_assoc]

theorem gram_pull {V : Matrix I I ℝ} (hv : V * over R = 1)
    (hg : over S = Vᵀ * over A * V) : A = Rᵀ * S * R := by
  apply over_inj
  rw [over_mul,over_mul,over_transpose,hg,Matrix.mul_assoc,Matrix.mul_assoc,
    hv,Matrix.mul_one,← Matrix.mul_assoc,← transpose_mul,hv,transpose_one,Matrix.one_mul]

theorem sheet_fits (hs : Aᵀ = A) (hr : R.det ≠ 0) (hm : Mutual A (sheet (grid R))) :
    Fits A (Index (grid R)) (grid R) := by
  obtain ⟨D,hD⟩ := gram_int hm (inv_col_mem hr)
  have hd := grid_index hr
  exact ⟨⟨R,D,hd ▸ Int.natAbs_pos.mpr hr,hd,gram_symm hs hD,
    gram_pull (nonsing_inv_mul _ (over_unit hr)) hD⟩,rfl⟩

theorem Complete.fits (f : Complete A L) (hs : Aᵀ = A) (ha : A.det ≠ 0) :
    ∃ G, Fits A (Index G) G ∧ L = sheet G := by
  obtain ⟨R,hR,rfl⟩ := f.basis ha
  exact ⟨_,sheet_fits hs hR f.integral,rfl⟩

end Bernoulli.Frame
