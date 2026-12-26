module

public import Bernoulli.IntegralImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral coordinates from a row basis of the dual lattice
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

def sheet (G : Parity.Grid I) : Set (I → ℝ) :=
  {x | ∀ v ∈ G, Whole (realVec v ⬝ᵥ x)}

theorem sheet_grid : x ∈ sheet (grid R) ↔ ∃ v, over R *ᵥ x = realVec v := by
  constructor
  · intro hx
    have hh (i : I) : Whole ((over R *ᵥ x) i) :=
      hx (Rᵀ.col i) ⟨_,mulVec_single_one Rᵀ i⟩
    choose v hv using hh
    exact ⟨v,(funext hv).symm⟩
  rintro ⟨v,hv⟩ _ ⟨u,rfl⟩
  rw [toLin'_apply,← over_vec,over_transpose,mulVec_transpose,← dotProduct_mulVec,hv]
  exact dot_int _ _

omit [DecidableEq I] in
theorem sheet_anti (hg : G ≤ H) : sheet H ⊆ sheet G :=
  fun _ hx _ hy => hx _ (hg hy)

theorem Complete.basis (f : Complete A L) (ha : A.det ≠ 0) :
    ∃ R : Mat I, R.det ≠ 0 ∧ L = sheet (grid R) := by
  obtain ⟨S,hS,hg⟩ := (f.image_full ha).basis
  obtain ⟨U,hU⟩ := grid_le_factor (f.image_large.trans hg.ge)
  have he : A = Sᵀ * Uᵀ := by
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose hU
  have hu : Uᵀ.det ≠ 0 := by
    rw [he,det_mul] at ha
    exact (mul_ne_zero_iff.mp ha).2
  have hi : Sᵀ.det ≠ 0 := by rwa [det_transpose]
  have hl (v : I → ℝ) : over A *ᵥ v = over Sᵀ *ᵥ over Uᵀ *ᵥ v :=
    by rw [he,over_mul,mulVec_mulVec]
  refine ⟨Uᵀ,hu,?_⟩
  ext x
  rw [sheet_grid]
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := f.integral_image hx
    have hm : v ∈ grid S := by rw [hg]; exact ⟨_,hx,hv⟩
    obtain ⟨z,hz⟩ := hm
    rw [toLin'_apply] at hz
    rw [hl,← hz,← over_vec] at hv
    exact ⟨z,over_injective hi hv⟩
  rintro ⟨v,hv⟩
  have hm : Sᵀ *ᵥ v ∈ f.image := by rw [← hg]; exact ⟨_,rfl⟩
  obtain ⟨z,hz,he⟩ := hm
  have hx : x = z := by
    apply over_injective ha
    rw [he,hl,hv,over_vec]
  exact hx.symm ▸ hz

omit [DecidableEq I] in
theorem Record.multiply (f : Record P G H) :
    ∃ a : ℕ, Rough P a ∧ ∀ x ∈ sheet G, (a:ℝ) • x ∈ sheet H := by
  obtain ⟨t,ht,he⟩ := f.lift
  refine ⟨t,ht,fun x hx v hv => ?_⟩
  have hu := hx _ (he _ hv)
  rw [realVec_smul,Int.cast_natCast,smul_dotProduct] at hu
  rw [dotProduct_smul]
  exact hu

end Bernoulli.Frame
