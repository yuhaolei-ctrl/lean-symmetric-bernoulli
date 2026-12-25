module

public import Bernoulli.SpanAppend
public import Bernoulli.PivotCost
import Mathlib.Tactic.Positivity

/-!
# Independence of a prescribed set of coordinates and its complement
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]

theorem prob_rectangle (P : Ω → Prop) (Q : Γ → Prop) :
    prob (fun p : Ω × Γ => P p.1 ∧ Q p.2) = prob P * prob Q := by
  simp only [prob_eq_mean,ind_and]
  exact mean_prod_mul (fun x => ind (P x)) (fun y => ind (Q y))

theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  rw [prob_eq_mean]
  simpa using (mean_const (Ω := Ω) 1)

theorem prob_le_one [Nonempty Ω] (P : Ω → Prop) : prob P ≤ 1 := by
  rw [prob_eq_mean]
  exact (mean_mono (fun x => ind_le (P x))).trans_eq (mean_const 1)

theorem prob_sub (P Q : Ω → Prop) :
    prob P - prob Q ≤ prob (fun x => P x ∧ ¬Q x) := by
  have h : prob (fun x => P x ∧ Q x) ≤ prob Q := prob_mono (fun _ h => h.2)
  rw [prob_split P Q]
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact add_le_add le_rfl h)

variable [Fintype ι] [DecidableEq ι]

theorem independent_part [Nonempty Ω] (J : Finset ι) (R : (J → Ω) → Prop) (P : Ω → Prop) :
    prob (fun x : ι → Ω => R (part J x) ∧ ∀ i ∉ J, P (x i)) =
      prob (fun x : ι → Ω => R (part J x)) * prob P ^ (Fintype.card ι - #J) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => Ω)
  let Q := fun x : {i // i ∉ J} → Ω => ∀ i, P (x i)
  have he : prob (fun x : ι → Ω => R (part J x)) = prob R := by
    exact (prob_equiv e (Q := fun p => R p.1) (fun _ => Iff.rfl)).trans (prob_fst _)
  have hq : prob Q = prob P ^ (Fintype.card ι - #J) := by
    unfold Q
    rw [prob_pi (fun _ => P),prod_const,card_univ,Fintype.card_subtype_compl,
      Fintype.card_coe]
  rw [he,← hq,← prob_rectangle]
  refine prob_equiv e (fun x => and_congr Iff.rfl ?_)
  exact ⟨fun h j => h j.val j.property,fun h i hi => h ⟨i,hi⟩⟩

theorem independent_part_joint [Nonempty Ω] (J : Finset ι) (R : Γ → (J → Ω) → Prop)
    (P : Ω → Prop) :
    prob (fun p : Γ × (ι → Ω) => R p.1 (part J p.2) ∧ ∀ i ∉ J, P (p.2 i)) =
      prob (fun p : Γ × (ι → Ω) => R p.1 (part J p.2)) * prob P ^ (Fintype.card ι - #J) := by
  rw [prob_prod (fun y x => R y (part J x) ∧ ∀ i ∉ J, P (x i)),
    prob_prod (fun y x => R y (part J x)),← mean_mul_const]
  exact congrArg mean (funext fun y => independent_part J (R y) P)

end Bernoulli
