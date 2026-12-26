module

public import Bernoulli.GridRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label invariance of the number of grids
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

variable {J : Type} [Fintype J] [DecidableEq J]

def Chart.relabel (C : Chart A h) (e : J ≃ I) : Chart (A.submatrix e e) h where
  R := C.R.submatrix e e
  D := C.D.submatrix e e
  pos := C.pos
  det := by rw [det_submatrix_equiv_self,C.det]
  symm := by rw [transpose_submatrix,C.symm]
  matrix := by
    rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
    exact congrArg (fun M : Mat I => M.submatrix e e) C.matrix

theorem mem_grid_submatrix (e : J ≃ I) (v : I → ℤ) :
    v ∘ e ∈ grid (R.submatrix e e) ↔ v ∈ grid R := by
  rw [grid,grid,transpose_submatrix]
  constructor
  · rintro ⟨w,hw⟩
    rw [toLin'_apply,submatrix_mulVec_equiv] at hw
    exact ⟨w ∘ e.symm,e.surjective.injective_comp_right hw⟩
  rintro ⟨w,rfl⟩
  exact ⟨w ∘ e,by rw [toLin'_apply,toLin'_apply,submatrix_mulVec_equiv,
    Function.comp_assoc,e.self_comp_symm,Function.comp_id]⟩

theorem count_submatrix_le (A : Mat I) (e : J ≃ I) (m : ℕ) :
    count A m ≤ count (A.submatrix e e) m := by
  let f : Family A m → Family (A.submatrix e e) m := fun G =>
    ⟨grid (G.property.chart.relabel e).R, G.property.chart.relabel e,rfl⟩
  refine Nat.cast_le.mpr (Fintype.card_le_of_injective f ?_)
  intro G H he
  have hx : grid (G.property.chart.R.submatrix e e) = grid (H.property.chart.R.submatrix e e) :=
    congrArg Subtype.val he
  apply Subtype.ext
  refine G.property.eq_grid.symm.trans (Eq.trans ?_ H.property.eq_grid)
  ext v
  rw [← mem_grid_submatrix e,hx,mem_grid_submatrix]

theorem count_relabel (A : Mat I) (e : J ≃ I) (m : ℕ) :
    count A m = count (A.submatrix e e) m := by
  apply le_antisymm (count_submatrix_le A e m)
  have he : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp
  exact (count_submatrix_le _ e.symm m).trans_eq (congrArg (fun B => count B m) he)

end Bernoulli.Frame
