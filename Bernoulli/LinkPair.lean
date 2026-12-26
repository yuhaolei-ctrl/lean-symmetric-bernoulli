module

public import Bernoulli.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A modular character for an integral quadratic difference
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Matrix Parity

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]
  {A : Sample I} {v : I → ZMod q} {x y : I → ℤ}

theorem link_solution (hA : ¬BitSingular A) (hq : (intBits A).det.natAbs ∣ q)
    (y : I → ℤ) : ∃ v ∈ nullGroup q A, Links A v y := by
  have hm : (q:ℤ) • y ∈ imageGrid A := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (imageGrid A).mkQ _ = 0
    rw [map_smul,natCast_zsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [det_index (int_det_ne hA)] at hq
    exact (addOrderOf_dvd_natCard _).trans hq
  obtain ⟨z,hz⟩ := hm
  change intBits A *ᵥ z = (q:ℤ) • y at hz
  refine ⟨reduceVec q z,?_,z,rfl,hz⟩
  rw [mem_nullGroup,← reduce_matrix,reduce_zero]
  exact ⟨y,hz⟩

omit [Fintype I] [DecidableEq I] [NeZero q] in
theorem reduce_word (a : I → Bool) : reduceVec q (intCol a) = wordVec (ZMod q) a := by
  funext i
  cases h : a i <;> simp [reduceVec,intCol,h]

omit [NeZero q] in
theorem whole_link (hA : ¬BitSingular A) (h : Links A v y)
    (hc : Whole (dualPair A x y)) : reduceVec q x ⬝ᵥ v = 0 := by
  obtain ⟨z,rfl,he⟩ := h
  have ht : realVec ((q:ℤ) • y) = bits A *ᵥ realVec z := by
    rw [← he,← cast_bits]
    exact funext (RingHom.map_mulVec (Int.castRingHom ℝ) _ z)
  have hu : dualPair A ((q:ℤ) • y) x = ((x ⬝ᵥ z:ℤ) : ℝ) := by
    rw [dual_symm,dualPair,ht,mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hA),one_mulVec]
    simp [realVec,dotProduct]
  rw [dual_smul,dual_symm A y x] at hu
  obtain ⟨t,ht⟩ := hc
  rw [← ht,← Int.cast_mul] at hu
  have heq : (q:ℤ) * t = x ⬝ᵥ z := by exact_mod_cast hu
  have hh : (((x ⬝ᵥ z):ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨t,heq.symm⟩
  simpa only [reduceVec,dotProduct,Int.cast_sum,Int.cast_mul] using hh

theorem linked_multiple (hv : v ∈ nullGroup q A) (h : Links A v y) :
    addOrderOf v • y ∈ imageGrid A := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (imageGrid A).mkQ _ = 0
  let z : nullGroup q A := ⟨v,hv⟩
  rw [map_nsmul,← bridge_apply z h,← map_nsmul]
  exact (congrArg (bridge q A) (Subtype.ext (addOrderOf_nsmul_eq_zero v))).trans (map_zero _)

theorem annihilator (hx : x ∈ imageGrid A) (hv : v ∈ nullGroup q A) :
    reduceVec q x ⬝ᵥ v = 0 := by
  obtain ⟨z,hz⟩ := hx
  change intBits A *ᵥ z = x at hz
  have ht : (binary (ZMod q) A)ᵀ = binary (ZMod q) A := by
    ext i j
    exact binary_symm A j i
  rw [← hz,reduce_matrix,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
    ht,mem_nullGroup.mp hv,zero_dotProduct]

theorem two_form (A : Sample I) (x y z w : I → ℤ) (he : x - y = z - w)
    (hx : Whole (dualPair A x x)) (hy : Whole (dualPair A y y))
    (hz : Whole (dualPair A z z)) (hw : Whole (dualPair A w w)) :
    Whole (dualPair A (x-z) ((2:ℤ) • (x-y))) := by
  have h (s t : I → ℤ) : dualPair A s s - dualPair A t t =
      2 * dualPair A (s-t) s - dualPair A (s-t) (s-t) := by
    rw [dual_sub,dual_sub,dual_symm A s (s-t),dual_symm A t (s-t),
      dual_sub,dual_sub,dual_symm A s t]
    ring
  have ht := (hx.sub hy).sub (hz.sub hw)
  rw [h x y,h z w,← he] at ht
  rw [dual_symm,dual_smul,Int.cast_ofNat,dual_symm A (x-y),dual_sub,dual_symm A x,dual_symm A z]
  convert ht using 1
  ring

end Bernoulli.Profile
