module

public import Bernoulli.SmoothRecord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer forms and their extensions to real coordinates
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

def over (A : Mat I) : Matrix I I ℝ := A.map (Int.castRingHom ℝ)

noncomputable def form (A : Mat I) (x y : I → ℝ) := x ⬝ᵥ over A *ᵥ y

omit [Fintype I] [DecidableEq I] in
theorem over_inj : Function.Injective (over (I := I)) := by
  intro A B he
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun C : Matrix I I ℝ => C i j) he)

omit [Fintype I] [DecidableEq I] in
theorem over_transpose (A : Mat I) : over Aᵀ = (over A)ᵀ := rfl

omit [DecidableEq I] in
theorem over_mul (A R : Mat I) : over (A*R) = over A * over R :=
  by classical exact map_mul (Int.castRingHom ℝ).mapMatrix A R

omit [DecidableEq I] in
theorem over_vec (A : Mat I) (v : I → ℤ) :
    over A *ᵥ realVec v = realVec (A *ᵥ v) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) A v i).symm

theorem over_det (A : Mat I) : (over A).det = (A.det:ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix A).det = _
  rw [← RingHom.map_det]
  rfl

theorem over_unit (h : A.det ≠ 0) : IsUnit (over A).det := by
  rw [over_det,isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr h

theorem over_injective (h : A.det ≠ 0) : Function.Injective (over A).mulVec :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (over_unit h))

omit [DecidableEq I] in
theorem dot_int (u v : I → ℤ) : Whole (realVec u ⬝ᵥ realVec v) := by
  refine ⟨u ⬝ᵥ v,?_⟩
  simp [dotProduct,realVec]

omit [DecidableEq I] in
theorem form_std (A : Mat I) (u v : I → ℤ) : Whole (form A (realVec u) (realVec v)) := by
  rw [form,over_vec]
  exact dot_int _ _

omit [DecidableEq I] in
theorem form_symm (ha : Aᵀ = A) (x y : I → ℝ) : form A x y = form A y x := by
  rw [form,form,dotProduct_mulVec,← mulVec_transpose,← over_transpose,ha,dotProduct_comm]

omit [DecidableEq I] in
theorem form_change (A : Mat I) (T : Matrix I I ℝ) (x y : I → ℝ) :
    form A (T *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Tᵀ * over A * T) *ᵥ y := by
  rw [form,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,← mulVec_transpose,
    transpose_transpose]

omit [DecidableEq I] in
theorem col_form (A : Mat I) (T : Matrix I I ℝ) (i j : I) :
    form A (T.col i) (T.col j) = (Tᵀ * over A * T) i j := by
  rw [form,dotProduct_mulVec]
  rfl

end Bernoulli.Frame
