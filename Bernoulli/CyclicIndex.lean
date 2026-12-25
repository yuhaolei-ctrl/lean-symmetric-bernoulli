module

public import Bernoulli.DualPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The index left after adjoining a single generator

Let G be the cokernel of the bit matrix over the integers. For a
chosen element v write g for the index of its cyclic subgroup.
Multiplication by g sends the entire group into that subgroup.
-/

@[expose] public section

namespace Bernoulli

open Matrix Module Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
  {B : Sample I} {v x y : I → ℤ} {g : ℕ}

noncomputable def plusOne (B : Sample I) (v : I → ℤ) := grow (imageGrid B) v

noncomputable def cyclicIndex (B : Sample I) (v : I → ℤ) :=
  Nat.card ((I → ℤ) ⧸ plusOne B v)

theorem finite_larger (hB : ¬BitSingular B) {L : Parity.Grid I} (hL : imageGrid B ≤ L) :
    Finite ((I → ℤ) ⧸ L) := by
  have hh : Nat.card ((I → ℤ) ⧸ imageGrid B) ≠ 0 :=
    (det_index (int_det_ne hB)).symm.trans_ne (Int.natAbs_ne_zero.mpr (int_det_ne hB))
  have : Finite ((I → ℤ) ⧸ imageGrid B) := Nat.finite_of_card_ne_zero hh
  exact Finite.of_surjective _ (Submodule.factor_surjective hL)

theorem cyclic_pos (hB : ¬BitSingular B) (v : I → ℤ) : 0 < cyclicIndex B v := by
  have : Finite ((I → ℤ) ⧸ plusOne B v) :=
    finite_larger hB (show imageGrid B ≤ plusOne B v from le_sup_left)
  exact Nat.card_pos

theorem cyclic_mem (B : Sample I) (v x : I → ℤ) :
    (cyclicIndex B v:ℤ) • x ∈ plusOne B v := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (plusOne B v).mkQ _ = 0
  rw [map_smul,natCast_zsmul]
  exact card_nsmul_eq_zero'

theorem one_coefficient (hx : x ∈ plusOne B v) :
    ∃ k : ℤ, x - k • v ∈ imageGrid B := by
  obtain ⟨w,hw,k,rfl⟩ := mem_grow.mp hx
  exact ⟨k,by rwa [add_sub_cancel_right]⟩

theorem cyclic_whole (hB : ¬BitSingular B) (hx : x ∈ plusOne B v)
    (hy : y ∈ plusOne B v) (hx' : Whole (dualPair B x x)) (hy' : Whole (dualPair B y y)) :
    Whole (dualPair B x y) := by
  obtain ⟨j,hj⟩ := one_coefficient hx
  obtain ⟨k,hk⟩ := one_coefficient hy
  have h1 := (image_shift hB hj hj).shift.mp hx'
  have h2 := (image_shift hB hk hk).shift.mp hy'
  apply (image_shift hB hj hk).shift.mpr
  rw [dual_scale,← sq] at h1 h2
  rw [dual_scale]
  exact Whole.cyclic h1 h2

theorem cyclic_clear (hB : ¬BitSingular B) (v : I → ℤ)
    (hx : Whole (dualPair B x x)) (hy : Whole (dualPair B y y)) :
    Whole (((cyclicIndex B v ^ 2:ℕ):ℝ) * dualPair B x y) := by
  let g : ℤ := cyclicIndex B v
  have hh {z : I → ℤ} (hz : Whole (dualPair B z z)) : Whole (dualPair B (g • z) (g • z)) := by
    rw [dual_scale,← Int.cast_mul]
    exact hz.scale _
  have ht := cyclic_whole hB (cyclic_mem B v x) (cyclic_mem B v y) (hh hx) (hh hy)
  rw [dual_scale,Int.cast_natCast,← sq,← Nat.cast_pow] at ht
  exact ht

end Bernoulli
