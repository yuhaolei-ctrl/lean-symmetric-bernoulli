module

public import Bernoulli.CoarseBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite norming set for linear forms
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]

open Parity

variable {s : ℕ}

def Small (x : I → ℤ) := energy (realVec x) ≤ 10 * Fintype.card I

noncomputable def net (I : Type) [Fintype I] : Finset (I → ℤ) := by
  classical
  exact (Fintype.piFinset (fun _ : I => box (10 * Fintype.card I))).filter Small

omit [DecidableEq I] in
@[simp] theorem in_net (x : I → ℤ) : x ∈ net I ↔ Small x := by
  classical
  rw [net,mem_filter]
  refine and_iff_right_of_imp ?_
  intro hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have h : lengthSq x ≤ ((10 * Fintype.card I:ℕ):ℝ) := by
    rw [lengthSq,dot_self,Nat.cast_mul,Nat.cast_ofNat]
    exact hx
  have he := projected_weight x (Function.Embedding.refl I) h
  have hl : (x i).natAbs ≤ 10*Fintype.card I := (single_le_sum
    (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he
  rw [mem_box,← Int.natCast_natAbs]
  exact_mod_cast hl

omit [DecidableEq I] in
theorem net_card : #(net I) ≤ 4096^Fintype.card I := by
  have h := balls (T := ↥(net I)) (v := Subtype.val) Subtype.val_injective
    (fun x => (in_net _).mp x.property)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

omit [DecidableEq I] in
theorem dual (v : I → ℝ) (hv : v ≠ 0) :
    ∃ x ∈ net I, √(Fintype.card I:ℝ) * √(energy v) ≤ realVec x ⬝ᵥ v := by
  let d := (Fintype.card I:ℝ)
  let r := 2 * √d / √(energy v)
  let w := r • v
  have hp := energy_pos hv
  have he : energy w = 4*d := by
    rw [show w = r • v from rfl,energy_smul]
    unfold r
    rw [div_pow,mul_pow,sq_sqrt (show 0 ≤ d by unfold d; positivity),sq_sqrt hp.le]
    field_simp
    ring
  refine ⟨floorVec w,(in_net _).mpr ((floor_bound w).trans ?_),?_⟩
  · rw [he]
    unfold d
    linarith
  have ht : (w - realVec (floorVec w)) ⬝ᵥ v ≤ √d * √(energy v) := by
    apply le_of_sq_le_sq _ (by unfold d; positivity)
    rw [mul_pow,sq_sqrt (show 0 ≤ d by unfold d; positivity),sq_sqrt hp.le]
    exact (dot_sq _ _).trans (mul_le_mul_of_nonneg_right (floor_error w) hp.le)
  have hh : w ⬝ᵥ v = 2 * (√d * √(energy v)) := by
    rw [show w = r • v from rfl,smul_dotProduct,smul_eq_mul,dot_self]
    unfold r
    field_simp
    rw [sq_sqrt hp.le]
  rw [sub_dotProduct,hh] at ht
  change √d * √(energy v) ≤ _
  linarith only [ht]

end Bernoulli.Arc
