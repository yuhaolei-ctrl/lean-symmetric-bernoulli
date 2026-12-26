module

public import Bernoulli.DenseInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projecting sparse modular solutions to a factor or dividing out that factor
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

variable {p : ℕ} [NeZero p] [NeZero q]

def Sparse {r : ℕ} (T : Matrix I I (ZMod r)) (z : I → ZMod r) (A : Sample I) : Prop :=
  ∃ v ≠ 0, (binary (ZMod r) A + T) *ᵥ v = z ∧ #(active v) ≤ Fintype.card I / 128

omit [DecidableEq I] in
theorem layer_eq {x y : ZMod (p*q)} :
    (p:ZMod (p*q))*x = (p:ZMod (p*q))*y ↔ rightMod p q x = rightMod p q y := by
  rw [← sub_eq_zero,← mul_sub,mul_zero_iff_right,map_sub,sub_eq_zero]

omit [Fintype I] [DecidableEq I] in
theorem layer_active (x : I → ZMod (p*q)) (i : I) :
    (p:ZMod (p*q)) * x i = 0 ↔ (rightMod p q ∘ x) i = 0 := mul_zero_iff_right _

omit [DecidableEq I] in
theorem lower_layer (T : Matrix I I (ZMod (p*q))) (z : I → ZMod (p*q)) :
    ∃ y, ∀ A, Sparse T z A → Sparse (T.map (leftMod p q)) (leftMod p q ∘ z) A ∨
      Sparse (T.map (rightMod p q)) y A := by
  classical
  let zs : I → ZMod (p*q) := fun i => ↑((z i).val / p)
  have hz (i : I) (h : leftMod p q (z i) = 0) : (p:ZMod (p*q))*zs i = z i := by
    unfold zs
    rw [← Nat.cast_mul,Nat.mul_div_cancel' ((left_zero_iff _).mp h),ZMod.natCast_zmod_val]
  refine ⟨rightMod p q ∘ zs,?_⟩
  rintro A ⟨v,hv,he,ha⟩
  have hl := project_solution (leftMod p q) he
  by_cases h : leftMod p q ∘ v = 0
  · right
    rw [h,mulVec_zero] at hl
    choose x hx using fun i => left_zero_lift (show leftMod p q (v i) = 0 from congrFun h i)
    have hxe : (p:ZMod (p*q)) • x = v := funext hx
    have hn (i : I) : (rightMod p q ∘ x) i = 0 ↔ v i = 0 := by
      rw [← layer_active,hx]
    refine ⟨rightMod p q ∘ x,fun hh => hv (funext fun i => (hn i).mp (congrFun hh i)),?_,?_⟩
    · let a := (binary (ZMod (p*q)) A + T) *ᵥ x
      have hai : (p:ZMod (p*q)) • a = z := by
        unfold a
        rw [← mulVec_smul,hxe,he]
      have he' : rightMod p q ∘ a = rightMod p q ∘ zs := funext fun i =>
        layer_eq.mp ((congrFun hai i).trans (hz i (congrFun hl.symm i)).symm)
      exact (project_solution (rightMod p q) (show (binary (ZMod (p*q)) A + T) *ᵥ x = a
        from rfl)).trans he'
    exact le_trans (card_le_card (fun i hi => mem_active.mpr fun ht =>
      mem_active.mp hi ((hn i).mpr ht))) ha
  left
  refine ⟨_,h,hl,le_trans (card_le_card ?_) ha⟩
  intro i hi
  exact mem_active.mpr fun hn => mem_active.mp hi (by rw [Function.comp_apply,hn,map_zero])

end Bernoulli.Arc
