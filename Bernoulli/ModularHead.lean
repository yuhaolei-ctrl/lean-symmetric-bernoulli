module

public import Bernoulli.KernelPair
public import Bernoulli.FieldStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zero fiber of the first coordinate over a general modulus
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]
  {B : Matrix I I (ZMod q)} {x : I → ZMod q} {a : ZMod q} {d : ℕ}

def solutions (B : Matrix I I (ZMod q)) := B.mulVecLin.ker.toAddSubgroup

omit [NeZero q] in
@[simp] theorem mem_solutions {y : I → ZMod q} :
    y ∈ solutions B ↔ B *ᵥ y = 0 := Iff.rfl

def query (x : I → ZMod q) : (I → ZMod q) →+ ZMod q where
  toFun y := x ⬝ᵥ y
  map_zero' := dotProduct_zero _
  map_add' _ _ := dotProduct_add _ _ _

def first : ((Unit ⊕ I) → ZMod q) →+ ZMod q where
  toFun z := z (inl ())
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero q] in
theorem head_eq (B : Matrix I I (ZMod q)) (x : I → ZMod q) (a : ZMod q)
    (z : Unit ⊕ I → ZMod q) :
    (augment B x a *ᵥ z) (inl ()) = a * z (inl ()) + x ⬝ᵥ (z ∘ inr) := by
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  rfl

omit [NeZero q] in
theorem tail_eq (B : Matrix I I (ZMod q)) (x : I → ZMod q) (a : ZMod q)
    (z : Unit ⊕ I → ZMod q) :
    (augment B x a *ᵥ z) ∘ inr = z (inl ()) • x + B *ᵥ (z ∘ inr) := by
  funext i
  change (augment B x a *ᵥ z) (inr i) = _
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm (z (inl ()))]
  rfl

omit [NeZero q] in
theorem zero_first (z : Unit ⊕ I → ZMod q) (he : z (inl ()) = 0) :
    z ∈ cut (solutions (augment B x a)) d ↔
      z ∘ inr ∈ cut (solutions B ⊓ (query x).ker) d := by
  have hh : z ∈ solutions (augment B x a) ↔ z ∘ inr ∈ solutions B ⊓ (query x).ker := by
    rw [mem_solutions,AddSubgroup.mem_inf,mem_solutions,AddMonoidHom.mem_ker]
    change _ ↔ _ ∧ x ⬝ᵥ (z ∘ inr) = 0
    have h := head_eq B x a z
    have t := tail_eq B x a z
    rw [he,mul_zero,zero_add] at h
    rw [he,zero_smul,zero_add] at t
    rw [← h,← t]
    constructor
    · intro e
      rw [e]
      exact ⟨rfl,rfl⟩
    · rintro ⟨ht,ha⟩
      funext i
      rcases i with ⟨⟨⟩⟩|i
      · exact ha
      exact congrFun ht i
  rw [mem_cut,mem_cut,hh]
  refine and_congr_right fun _ => ⟨fun h => funext fun i => congrFun h (inr i),?_⟩
  intro h
  funext i
  rcases i with ⟨⟨⟩⟩|i
  · rw [Pi.smul_apply,he,smul_zero,Pi.zero_apply]
  exact congrFun h i

omit [NeZero q] in
theorem modular_step (B : Matrix I I (ZMod q)) (x : I → ZMod q) (a : ZMod q) :
    CyclicStep (solutions B) (solutions (augment B x a))
      (solutions B ⊓ (query x).ker) first := by
  refine ⟨inf_le_left,fun d => ?_⟩
  let M := solutions (augment B x a)
  let U := solutions B ⊓ (query x).ker
  let e : (firstMap M first d).ker ≃ cut U d := {
    toFun := fun z => ⟨z.val.val ∘ inr,(zero_first _ z.property).mp z.val.property⟩
    invFun := fun z => ⟨⟨Sum.elim (fun _ => 0) z.val,(zero_first _ rfl).mpr z.property⟩,rfl⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      funext i
      rcases i with ⟨⟨⟩⟩ | i
      · exact (show z.val.val (inl ()) = 0 from z.property).symm
      rfl
    right_inv := fun _ => rfl }
  rw [num,num,heads,← Nat.card_congr e]
  exact (AddSubgroup.card_ker_mul_card_range _).symm

end Bernoulli.Profile
