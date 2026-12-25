module

public import Bernoulli.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary inequalities for uniform counting probabilities

The two-term Bonferroni inequality is proved with a common bound on all
pair intersections. No independence assumption is used.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {Ω I : Type} [Finite Ω]

theorem prob_congr {P Q : Ω → Prop} (h : ∀ x, P x ↔ Q x) : prob P = prob Q :=
  congrArg prob (funext (fun x => propext (h x)))

theorem prob_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hinj : Function.Injective (fun x : Subtype P => (⟨x.val,h x.val x.property⟩ : Subtype Q)) :=
    fun _ _ e => Subtype.ext (congrArg (fun a : Subtype Q => a.val) e)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hinj)

theorem prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  unfold prob
  positivity

theorem prob_of_empty {P : Ω → Prop} (h : ∀ x, ¬ P x) : prob P = 0 := by
  rw [prob]
  have : IsEmpty (Subtype P) := ⟨fun x => h x.val x.property⟩
  simp

@[simp] theorem prob_false : prob (fun _ : Ω => False) = 0 :=
  prob_of_empty fun _ => id

theorem prob_eq_filter [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    prob P = (#{x | P x} : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [prob, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_or_add_and (P Q : Ω → Prop) :
    prob (fun x => P x ∨ Q x) + prob (fun x => P x ∧ Q x) = prob P + prob Q := by
  classical
  let := Fintype.ofFinite Ω
  simp only [prob_eq_filter, filter_or, filter_and, ← add_div, ← Nat.cast_add,
    card_union_add_card_inter]

theorem prob_or_le (P Q : Ω → Prop) :
    prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  rw [← prob_or_add_and]
  exact le_add_of_nonneg_right (prob_nonneg _)

theorem prob_split (P Q : Ω → Prop) :
    prob P = prob (fun x => P x ∧ Q x) + prob (fun x => P x ∧ ¬ Q x) := by
  rw [← prob_or_add_and, prob_of_empty (P := fun x => (P x ∧ Q x) ∧ P x ∧ ¬Q x)
    (fun _ h => h.2.2 h.1.2), add_zero]
  exact prob_congr (by intro x; by_cases h : Q x <;> simp [h])

theorem prob_union_le_sum (s : Finset I) (P : I → Ω → Prop) :
    prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [exists_mem_insert, sum_insert hi]
    exact (prob_or_le _ _).trans (add_le_add le_rfl ih)

theorem prob_union_le (s : Finset I) (P : I → Ω → Prop) (q : ℝ)
    (hp : ∀ i ∈ s, prob (P i) ≤ q) :
    prob (fun x => ∃ i ∈ s, P i x) ≤ (#s : ℝ) * q := by
  refine (prob_union_le_sum s P).trans ?_
  simpa using (sum_le_sum hp)

theorem bonferroni (s : Finset I) (P : I → Ω → Prop) (q : ℝ)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → prob (fun x => P i x ∧ P j x) ≤ q) :
    (∑ i ∈ s, prob (P i)) ≤
      prob (fun x => ∃ i ∈ s, P i x) + ((#s).choose 2 : ℝ) * q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hr := ih fun j hj k hk => hp j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have h : prob (fun x => P i x ∧ ∃ j ∈ s, P j x) ≤ (#s : ℝ) * q := by
      have e : (fun x => P i x ∧ ∃ j ∈ s, P j x) =
          (fun x => ∃ j ∈ s, P i x ∧ P j x) := by
        funext x
        apply propext
        constructor
        · rintro ⟨h₁, j, hj, h₂⟩
          exact ⟨j,hj,h₁,h₂⟩
        · rintro ⟨j,hj,h₁,h₂⟩
          exact ⟨h₁,j,hj,h₂⟩
      rw [e]
      exact prob_union_le s (fun j x => P i x ∧ P j x) q fun j hj =>
        hp i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have he := prob_or_add_and (P i) (fun x => ∃ j ∈ s, P j x)
    simp only [exists_mem_insert, sum_insert hi, card_insert_of_notMem hi,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    linarith only [hr,h,he]

end Bernoulli
