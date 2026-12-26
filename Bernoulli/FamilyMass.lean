module

public import Bernoulli.StepLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform treatment of maximal extensions with and without a mark
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open ZoneBounds
variable {i j : ℕ}
set_option exponentiation.threshold 3000
variable [Fintype J] [DecidableEq J] {L : Set (I → ℝ)} {C : Mat I} {p P M : ℕ}

def Eligible (p : ℕ) (C : Mat I) (L : Set (I → ℝ)) :=
  Complete C L ∧ (p = 1 ∨ Flag p L)

noncomputable def mass (p : ℕ) (C : Mat I) : ℝ :=
  Nat.card {L // Eligible p C L}

omit [DecidableEq I] in
theorem mass_nonneg (p : ℕ) (C : Mat I) : 0 ≤ mass p C := Nat.cast_nonneg _

omit [DecidableEq I] in
theorem finite_eligible (h : Finite {L // Complete C L}) (p : ℕ) :
    Finite {L // Eligible p C L} :=
  Finite.of_injective (fun x => (⟨x.val,x.property.1⟩ : {L // Complete C L}))
    (fun _ _ he => Subtype.ext (congrArg (fun x : {L // Complete C L} => x.val) he))

theorem mass_one (g : Good P M C) :
    mass 1 C ≤ moment 2 M 0 C := by
  let X := {L // Eligible 1 C L}
  obtain ⟨e⟩ := g.encode (fun x : X => x.val) Subtype.val_injective
    (fun x => x.property.1) (Icc 1 M) (fun _ _ _ h => h)
  have he := Nat.card_le_card_of_injective _ e.injective
  rw [Nat.card_eq_fintype_card (α := catalog C _),Fintype.card_coe] at he
  refine le_trans (Nat.cast_le.mpr he) ((catalog_bound _ _).trans ?_)
  apply sum_le_sum
  intro j hj
  apply le_mul_of_one_le_left count_pos
  rw [damp,pow_zero,div_one]
  exact (root_ge (mem_Icc.mp hj).1).trans (boost_root _ _)

omit [DecidableEq I] in
theorem mass_prime (hp : p.Prime) (C : Mat I) : mass p C = flagCount p C := by
  simp only [mass,Eligible,hp.ne_one,false_or,flagCount]

theorem mass_finite (g : Good P M C) (p : ℕ) :
    Finite {L // Eligible p C L} := finite_eligible g.finite p

theorem mass_estimate {X : Ω → Mat I} {R : Ω → Prop} {F : ℝ}
    (hp : p = 1 ∨ p.Prime) (hle : p ≤ P)
    (h : ∀ a, Nat.Prime a → mean (fun B => ind (R B) * moment a M 0 (X B)) ≤ F) :
    mean (fun B => ind (R B ∧ Good P M (X B)) * mass p (X B)) ≤ F/(p:ℝ)^2 := by
  rcases hp with rfl | hp
  · rw [Nat.cast_one,one_pow,div_one]
    refine le_trans (mean_mono ?_) (h 2 Nat.prime_two)
    intro B
    by_cases hb : R B ∧ Good P M (X B)
    · rw [ind_of_true hb,ind_of_true hb.1,one_mul,one_mul]
      exact mass_one hb.2
    rw [ind_of_false hb,zero_mul]
    exact mul_nonneg (ind_nonneg _) (moment_pos _ _ _ _)
  simp_rw [mass_prime hp]
  exact mark_good hp hle (h p hp)

end Bernoulli.Exchange
