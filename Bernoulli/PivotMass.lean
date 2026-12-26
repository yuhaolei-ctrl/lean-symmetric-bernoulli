module

public import Bernoulli.SimpleBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relabelled branches and a test for exceptional deletions
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}

theorem solve_relabel (e : J ≃ I) (B : Sample I) (x : I → Bool) :
    solveCol (relabel e B) (x ∘ e) = solveCol B x ∘ e := by
  rw [solveCol,solveCol,bits_relabel,inv_submatrix_equiv,submatrix_mulVec_equiv]
  rw [show colVec (x ∘ e) = colVec x ∘ e from rfl,
    Function.comp_assoc,e.self_comp_symm,Function.comp_id]

theorem quad_relabel (e : J ≃ I) (B : Sample I) (x : I → Bool) :
    quad (relabel e B) (x ∘ e) = quad B x := by
  rw [quad,quad,solve_relabel]
  exact e.sum_comp (fun i => colVec x i * solveCol B x i)

theorem branch_relabel (e : J ≃ I) (h : Branch B x) : Branch (relabel e B) (x ∘ e) := by
  rw [Branch,← corank_pos,corank_relabel,corank_pos,quad_relabel,Bulk.Within,Short,solve_relabel,
    energy_comp,Fintype.card_congr e]
  exact h

theorem branches_le (e : J ≃ I) (B : Sample I) :
    branchCount B ≤ branchCount (relabel e B) := by
  refine Nat.card_le_card_of_injective (fun x : Subtype (Branch B) =>
    (⟨x.val ∘ e,branch_relabel e x.property⟩ : Subtype (Branch (relabel e B)))) ?_
  intro x y h
  exact Subtype.ext (e.surjective.injective_comp_right (congrArg Subtype.val h))

def Light (B : Sample I) (w : Unit ⊕ I → Bool) :=
  Fits Fresh B w ∧ energy (solveCol B (cross w)) ≤ (Fintype.card I:ℝ)^2

def OnSet (E : Sample I → Prop) (p : Sample I × (Unit ⊕ I → Bool)) :=
  E p.1 ∧ Light p.1 p.2

theorem light_branch (h : Light B w) : Branch B (cross w) := by
  refine ⟨h.1.1,Or.inr h.2,?_⟩
  obtain ⟨a,he⟩ := h.1.admissible.2.2
  rw [← he]
  cases a <;> simp [Whole,bit]

theorem light_count (B : Sample I) :
    Nat.card (Subtype (Light B)) ≤ branchCount B := by
  refine Nat.card_le_card_of_injective (fun w : Subtype (Light B) =>
    (⟨cross w.val,light_branch w.property⟩ : Subtype (Branch B))) ?_
  intro x y h
  exact Subtype.ext (fits_row_unique x.property.1 y.property.1 (congrArg Subtype.val h))

theorem light_cost (B : Sample I) :
    prob (Light B) ≤ (1/2:ℝ)^(Fintype.card I + 1) * branchCount B := by
  rw [prob,Nat.card_fun,Nat.card_eq_fintype_card (α := Unit ⊕ I)]
  simp only [Fintype.card_sum,Fintype.card_unit,add_comm 1 (Fintype.card I),Nat.card_eq_fintype_card
    (α := Bool),Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_pow,one_pow,one_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (light_count B)) (by positivity)

end Bernoulli.Transfer
