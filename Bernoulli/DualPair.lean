module

public import Bernoulli.Whole
import Mathlib.Tactic.Ring

/-!
# The inverse pairing on the integer lattice

All pairings with image lattice vectors are integral, so on any
cyclic extension they have a single scalar description modulo one.
-/

@[expose] public section

namespace Bernoulli

open Matrix Module Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
  {B : Sample I} {x y v : I → ℤ}

noncomputable def dualPair (B : Sample I) (x y : I → ℤ) : ℝ :=
  realVec x ⬝ᵥ (bits B)⁻¹ *ᵥ realVec y

theorem dual_symm (B : Sample I) (x y : I → ℤ) : dualPair B x y = dualPair B y x := by
  rw [dualPair,dualPair,dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,
    bits_symmetric,dotProduct_comm]

theorem dual_add (B : Sample I) (x y z : I → ℤ) :
    dualPair B (x+y) z = dualPair B x z + dualPair B y z := by
  rw [dualPair,realVec_add,add_dotProduct]; rfl

theorem dual_sub (B : Sample I) (x y z : I → ℤ) :
    dualPair B (x-y) z = dualPair B x z - dualPair B y z := by
  rw [dualPair,realVec_sub,sub_dotProduct]; rfl

theorem dual_smul (B : Sample I) (x y : I → ℤ) (a : ℤ) :
    dualPair B (a • x) y = (a:ℝ) * dualPair B x y := by
  rw [dualPair,realVec_smul,smul_dotProduct]; rfl

theorem dual_scale (B : Sample I) (x y : I → ℤ) (a b : ℤ) :
    dualPair B (a • x) (b • y) = (a:ℝ) * b * dualPair B x y := by
  rw [dual_smul,dual_symm,dual_smul,dual_symm B y x,mul_assoc]

theorem dual_self (B : Sample I) (x : I → Bool) :
    dualPair B (intCol x) (intCol x) = quad B x := by
  rw [dualPair,real_intCol]; rfl

theorem dual_difference (B : Sample I) (x y z : I → Bool) :
    dualPair B (intCol x - intCol z) (intCol y - intCol z) =
      (colVec x - colVec z) ⬝ᵥ (solveCol B y - solveCol B z) := by
  rw [dualPair,realVec_sub,realVec_sub,real_intCol,real_intCol,real_intCol,mulVec_sub]; rfl

noncomputable def imageGrid (B : Sample I) := LinearMap.range (intBits B).toLin'

theorem image_whole (hB : ¬BitSingular B) (hx : x ∈ imageGrid B) (y : I → ℤ) :
    Whole (dualPair B x y) := by
  obtain ⟨z,hz⟩ := hx
  have hr : realVec x = bits B *ᵥ realVec z := by
    rw [← cast_bits]
    change (Int.castRingHom ℝ) ∘ x =
      (intBits B).map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ z)
    funext i
    rw [← RingHom.map_mulVec,show intBits B *ᵥ z = x from hz]
    rfl
  rw [dual_symm,dualPair,hr,mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hB),one_mulVec]
  refine ⟨y ⬝ᵥ z,?_⟩
  simp [dotProduct,realVec]

theorem image_shift (hB : ¬BitSingular B) {x' y' : I → ℤ}
    (hx : x-x' ∈ imageGrid B) (hy : y-y' ∈ imageGrid B) :
    Whole (dualPair B x y - dualPair B x' y') := by
  have hh := (image_whole hB hx y).add (image_whole hB hy x')
  rw [dual_sub,dual_sub,dual_symm B y x',dual_symm B y' x',sub_add_sub_cancel] at hh
  exact hh

end Bernoulli
