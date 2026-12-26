module

public import Bernoulli.IntegralSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer image of a maximal integral set
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

omit [DecidableEq I] in
theorem form_add (A : Mat I) (x y z : I → ℝ) :
    form A (x+y) z = form A x z + form A y z := add_dotProduct _ _ _

omit [DecidableEq I] in
theorem form_scale (A : Mat I) (c : ℝ) (x y : I → ℝ) :
    form A (c • x) y = c * form A x y := smul_dotProduct _ _ _

omit [DecidableEq I] in
theorem form_both (A : Mat I) (c d : ℝ) (x y : I → ℝ) :
    form A (c • x) (d • y) = (c*d) * form A x y := by
  rw [form_scale,form,form,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_assoc]

namespace Complete

variable (f : Complete A L)
include f

omit [DecidableEq I] in
theorem zero : 0 ∈ L := realVec_zero ▸ f.std 0

omit [DecidableEq I] in
theorem add (hx : x ∈ L) (hy : y ∈ L) : x+y ∈ L := by
  have he (z) (hz : z ∈ L) : Whole (form A (x+y) z) := by
    rw [form_add]
    exact (f.integral _ hx _ hz).add (f.integral _ hy _ hz)
  apply f.maximal _ _ he
  rw [form,mulVec_add,dotProduct_add]
  exact (he x hx).add (he y hy)

omit [DecidableEq I] in
theorem scale (a : ℤ) (hx : x ∈ L) : (a:ℝ) • x ∈ L := by
  apply f.maximal
  · rw [form_both,← Int.cast_mul]
    exact (f.integral _ hx _ hx).scale _
  intro y hy
  rw [form_scale]
  exact (f.integral _ hx _ hy).scale _

theorem integral_image (hx : x ∈ L) : ∃ v, over A *ᵥ x = realVec v := by
  have he (i : I) : Whole ((over A *ᵥ x) i) := by
    have hh : realVec (Pi.single i (1:ℤ)) = Pi.single i (1:ℝ) := by
      funext j
      simp [realVec,Pi.single_apply]
    have hu := f.integral _ (f.std (Pi.single i 1)) _ hx
    rwa [hh,form,single_one_dotProduct] at hu
  choose v hv using he
  exact ⟨v,(funext hv).symm⟩

def image : Parity.Grid I where
  carrier := {v | ∃ x ∈ L, over A *ᵥ x = realVec v}
  add_mem' := by
    rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨_,f.add hx hy,by rw [mulVec_add,ex,ey,realVec_add]⟩
  zero_mem' := ⟨_,f.zero,by rw [mulVec_zero,realVec_zero]⟩
  smul_mem' := by
    rintro a u ⟨x,hx,ex⟩
    exact ⟨_,f.scale a hx,by rw [mulVec_smul,ex,realVec_smul]⟩

theorem image_large : grid Aᵀ ≤ f.image := by
  rw [grid,transpose_transpose]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,f.std v,over_vec A v⟩

theorem image_full (ha : A.det ≠ 0) : Full f.image := by
  have hp := grid_index (R := Aᵀ) (by rwa [det_transpose])
  rw [det_transpose] at hp
  have h : 0 < Index (grid Aᵀ) := hp ▸ Int.natAbs_pos.mpr ha
  exact Full.mono ⟨_,h,annihilate h⟩ f.image_large

end Complete

end Bernoulli.Frame
