module

public import Bernoulli.PivotMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability of a short singular extension over a prescribed exceptional set
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}

noncomputable def charge (E : Sample I → Prop) :=
  mean (fun B => ind (E B) * (branchCount B:ℝ))

theorem charge_relabel (e : J ≃ I) (E : Sample I → Prop) :
    charge E ≤ charge (E ∘ (relabel e).symm) := by
  unfold charge
  rw [mean_equiv (relabel e).symm (g := fun B =>
    ind (E B) * (branchCount (relabel e B):ℝ)) (f := fun B =>
    ind ((E ∘ (relabel e).symm) B) * (branchCount B:ℝ)) (by intro B; simp)]
  exact mean_mono fun B =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (branches_le e B)) (ind_nonneg _)

theorem on_set_cost (E : Sample I → Prop) :
    prob (OnSet E) ≤ (1/2:ℝ)^(Fintype.card I + 1) * charge E := by
  rw [show OnSet E = fun p => E p.1 ∧ Light p.1 p.2 from rfl,
    prob_prod (fun B w => E B ∧ Light B w),charge,← mean_const_mul]
  apply mean_mono
  intro B
  by_cases h : E B
  · simp only [h,true_and,ind_of_true,one_mul]
    exact light_cost B
  simp [h]

theorem too_rare {c ε : ℝ}
    (h : ∀ E : Sample (Fin n) → Prop, prob E ≤ c → charge E ≤ ε)
    (hn : Fintype.card I = n) {E : Sample I → Prop} (he : prob E ≤ c) :
    prob (OnSet E) ≤ (1/2:ℝ)^(n+1) * ε := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine (on_set_cost E).trans ?_
  rw [hn]
  refine mul_le_mul_of_nonneg_left ((charge_relabel e E).trans (h _ ?_)) (by positivity)
  rwa [prob_equiv (relabel e).symm (P := E ∘ (relabel e).symm) (Q := E) (fun _ => Iff.rfl)]

def Fault (E : Sample I → Prop) (A : Sample (Unit ⊕ I)) :=
  E (core A) ∧ Light (core A) (headRow A)

theorem fault_cost (E : Sample I → Prop) :
    prob (Fault E) ≤ (1/2:ℝ)^(Fintype.card I + 1) * charge E := by
  rw [prob_equiv (borderEquiv I) (P := Fault E) (Q := OnSet E) (fun _ => Iff.rfl)]
  exact on_set_cost E

end Bernoulli.Transfer
