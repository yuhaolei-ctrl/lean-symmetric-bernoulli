module

public import Bernoulli.FamilyMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relabeling the maximal extensions of an integral form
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
omit [DecidableEq I] [DecidableEq J]

theorem form_reindex (e : J ≃ I) (C : Mat I) (x y : J → ℝ) :
    form (C.submatrix e e) x y = form C (x ∘ e.symm) (y ∘ e.symm) := by
  change x ⬝ᵥ (over C).submatrix e e *ᵥ y = _
  rw [submatrix_mulVec_equiv,form]
  exact Fintype.sum_equiv e _ _ fun i => by simp

def moved (e : J ≃ I) (L : Set (I → ℝ)) := {x : J → ℝ | x ∘ e.symm ∈ L}

omit [Fintype I] [Fintype J] in
theorem moved_injective (e : J ≃ I) : Function.Injective (moved e) := by
  intro L U h
  ext x
  have he : x ∘ e ∈ moved e L ↔ x ∘ e ∈ moved e U := by rw [h]
  simpa [moved,Function.comp_assoc] using he

theorem moved_complete (e : J ≃ I) (g : Complete C L) :
    Complete (C.submatrix e e) (moved e L) := by
  refine ⟨fun z => g.std (z ∘ e.symm),?_,?_⟩
  · intro x hx y hy
    rw [form_reindex]
    exact g.integral _ hx _ hy
  intro x hx h
  rw [form_reindex] at hx
  apply g.maximal _ hx
  intro y hy
  have hh : y ∘ e ∈ moved e L := by simpa [moved,Function.comp_assoc]
  have he := h _ hh
  rw [form_reindex] at he
  simpa [Function.comp_assoc] using he

omit [Fintype I] [Fintype J] in
theorem moved_flag (e : J ≃ I) (h : Flag p L) : Flag p (moved e L) := by
  obtain ⟨x,hx,hn,hp⟩ := h
  refine ⟨x ∘ e,by simpa [moved,Function.comp_assoc],fun hu => hn ?_,?_⟩
  · apply standard_iff.mpr
    intro i
    simpa using standard_iff.mp hu (e.symm i)
  exact standard_iff.mpr fun i => standard_iff.mp hp (e i)

def moveEligible (e : J ≃ I) (C : Mat I) (p : ℕ) :
    {L // Eligible p C L} ↪ {L // Eligible p (C.submatrix e e) L} where
  toFun L := ⟨moved e L.val,moved_complete e L.property.1,L.property.2.imp_right (moved_flag e)⟩
  inj' _ _ h := Subtype.ext (moved_injective e (congrArg
    (fun a : {L // Eligible p (C.submatrix e e) L} => a.val) h))

theorem move_finite (e : J ≃ I) (h : Finite {L // Complete (C.submatrix e e) L}) :
    Finite {L // Complete C L} :=
  Finite.of_injective (fun a => (⟨_,moved_complete e a.property⟩ :
    {L // Complete (C.submatrix e e) L})) (fun _ _ he =>
      Subtype.ext (moved_injective e (congrArg
        (fun a : {L // Complete (C.submatrix e e) L} => a.val) he)))

theorem move_mass (e : J ≃ I) (h : Finite {L // Complete (C.submatrix e e) L}) (p : ℕ) :
    mass p C ≤ mass p (C.submatrix e e) := by
  have := finite_eligible h p
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (moveEligible e C p).injective)

end Bernoulli.Exchange
