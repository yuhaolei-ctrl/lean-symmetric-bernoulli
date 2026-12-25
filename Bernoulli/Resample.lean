module

public import Bernoulli.ThreeBits
import Mathlib.Tactic.Ring

/-!
# Independent resampling on a rectangular block

For a set of outside rows, toggle the three selected entries in each row,
together with their transposes. This is a permutation of the sample space for
each fixed pattern of toggles. The row equations decouple on that block.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι : Type}

/-- Toggle a sample by a directed mask and its transpose. -/
def maskEquiv (f : ι → ι → Bool) : Sample ι ≃ Sample ι :=
  let g : Sample ι := Sym2.lift ⟨fun i j => f i j ^^ f j i,fun _ _ => Bool.xor_comm _ _⟩
  let h : Sample ι → Sample ι := fun A p => g p ^^ A p
  have e : Function.Involutive h := by
    intro A
    funext p
    simp [h]
  ⟨h,h,e,e⟩

theorem mask_apply (f : ι → ι → Bool) (A : Sample ι) (i j : ι) :
    maskEquiv f A s(i,j) = (f i j ^^ f j i ^^ A s(i,j)) := rfl

/-- Read a triple after toggling the three bits of a row. -/
def shiftTriple (z : Triple) : Triple ≃ Triple :=
  let f : Triple → Triple := fun x => (x.1 ^^ z.1, x.2.1 ^^ z.2.1, x.2.2 ^^ z.2.2)
  have h : Function.Involutive f := by
    rintro ⟨x,y,w⟩
    simp [f]
  ⟨f,f,h,h⟩

/-- The independent toggles of the triples in the outside rows. -/
def rowShifts (T : Finset ι) (a b c : ι) (A : Sample ι) : (T → Triple) ≃ (T → Triple) :=
  Equiv.piCongrRight (fun k =>
    shiftTriple (A s(k.val,a), A s(k.val,b), A s(k.val,c)))

variable [DecidableEq ι]

/-- The directed mask of the chosen rectangular block. -/
def rectangle (T : Finset ι) (a b c : ι) (t : T → Triple) (i j : ι) : Bool :=
  if hi : i ∈ T then
    if j = a then (t ⟨i,hi⟩).1 else if j = b then (t ⟨i,hi⟩).2.1 else
    if j = c then (t ⟨i,hi⟩).2.2 else false
  else false

def reroll (T : Finset ι) (a b c : ι) (t : T → Triple) : Sample ι ≃ Sample ι :=
  maskEquiv (rectangle T a b c t)

variable {T : Finset ι} {a b c : ι}

theorem reroll_off (t : T → Triple) (A : Sample ι) {i j : ι}
    (hi : i ∉ T) (hj : j ∉ T) : reroll T a b c t A s(i,j) = A s(i,j) := by
  rw [reroll, mask_apply]
  simp [rectangle,hi,hj]

theorem reroll_triple (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : T → Triple) (A : Sample ι) (k : T) :
    (reroll T a b c t A s(k.val,a),reroll T a b c t A s(k.val,b),
      reroll T a b c t A s(k.val,c)) = rowShifts T a b c A t k := by
  simp only [reroll, mask_apply, rectangle, dite_eq_left k.property, dite_eq_right ha,
    dite_eq_right hb, dite_eq_right hc, ite_true, ite_eq_right hab.symm, ite_eq_right hac.symm,
    ite_eq_right hbc.symm, Bool.xor_false]
  rfl

variable [Fintype ι]

/-- The fixed contribution from all columns other than the chosen three. -/
def remainderAt (a b c : ι) (A : Sample ι) (v : ι → ℝ) (k : ι) : ℝ :=
  -∑ j ∈ univ \ {a,b,c}, bits A k j * v j

theorem reroll_equation (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v : ι → ℝ} (t : T → Triple) (A : Sample ι) (k : T)
    (hz : v ∈ nullSpace (reroll T a b c t A)) :
    ThreeEq (v a) (v b) (v c) (remainderAt a b c A v k.val)
      (rowShifts T a b c A t k) := by
  rw [← reroll_triple ha hb hc hab hac hbc]
  let C := reroll T a b c t A
  have h := congrFun (mem_nullSpace.mp hz) k.val
  change (∑ j, bits C k.val j * v j) = 0 at h
  rw [← sum_sdiff (subset_univ ({a,b,c} : Finset ι)), add_comm] at h
  have hk : k.val ≠ a ∧ k.val ≠ b ∧ k.val ≠ c :=
    ⟨fun e => ha (e ▸ k.property), fun e => hb (e ▸ k.property), fun e => hc (e ▸ k.property)⟩
  have hr : ∑ j ∈ univ \ {a,b,c}, bits C k.val j * v j =
      ∑ j ∈ univ \ {a,b,c}, bits A k.val j * v j := by
    refine sum_congr rfl fun j hj => ?_
    have h' := (mem_sdiff.mp hj).2
    simp only [mem_insert,mem_singleton,not_or] at h'
    have he : C s(k.val,j) = A s(k.val,j) := by
      rw [show C = maskEquiv (rectangle T a b c t) A from rfl, mask_apply]
      by_cases hjt : j ∈ T <;> simp [rectangle,hjt,h'.1,h'.2.1,h'.2.2,hk.1,hk.2.1,hk.2.2]
    rw [bits_apply,bits_apply,he]
  rw [hr, sum_insert (by simp [hab,hac]),sum_pair hbc,← add_assoc] at h
  exact eq_neg_of_add_eq_zero_left h

theorem prob_reroll (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v : ι → ℝ} (hva : v a ≠ 0) (hvb : v b ≠ 0) (hvc : v c ≠ 0) (A : Sample ι) :
    prob (fun t => v ∈ nullSpace (reroll T a b c t A)) ≤ (3/8 : ℝ)^#T := by
  let P : (T → Triple) → Prop := fun x => ∀ k : T,
    ThreeEq (v a) (v b) (v c) (remainderAt a b c A v k.val) (x k)
  calc
    _ ≤ prob (fun t => P (rowShifts T a b c A t)) := prob_mono fun t h k =>
      reroll_equation ha hb hc hab hac hbc t A k h
    _ = prob P := prob_equiv (rowShifts T a b c A) (fun _ => Iff.rfl)
    _ ≤ _ := by
      simpa only [Fintype.card_coe] using prob_three_pi hva hvb hvc
        (fun k : T => remainderAt a b c A v k.val)

end Bernoulli
