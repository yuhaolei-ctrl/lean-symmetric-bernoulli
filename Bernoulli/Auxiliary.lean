module

public import Bernoulli.SpanTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound for the auxiliary sampling probability

Each fresh column in the target but outside the current span increases
the dimension. We only need a factor of two of slack per column.
-/

@[expose] public section

namespace Bernoulli

open Finset Module

variable {K E Ω : Type} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Fintype Ω]

omit [FiniteDimensional K E] [Fintype Ω] in
theorem sampledSpan_cons {j : ℕ} (f : Ω → E) (u : Ω) (x : Fin j → Ω) :
    sampledSpan K f (Fin.cons u x) = Submodule.span K {f u} ⊔ sampledSpan K f x := by
  have he : f ∘ (Fin.cons u x : Fin (j+1) → Ω) = Fin.cons (f u) (f ∘ x) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [sampledSpan,he,colSpace_cons]
  rfl

theorem aux_successor {m j : ℕ} (hj : j < m)
    (f : Ω → E) (V : Submodule K E)
    (h : ∀ U : Submodule K E, finrank K U < m → stepMass f U ≤ stepMass f V / 2)
    (x : Fin j → Ω) (hx : Ready (sampledSpan K f) j V x) :
    stepMass f V / 2 ≤ prob (fun u => Ready (sampledSpan K f) (j+1) V (Fin.cons u x)) := by
  let U := sampledSpan K f x
  have hy : U ≤ V := hx.1
  have hi : j ≤ finrank K U := hx.2
  have he (u : Ω) (hu : f u ∈ V) :
      sampledSpan K f (Fin.cons u x) ≤ V := by
    rw [sampledSpan_cons]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) hy
  by_cases hr : j+1 ≤ finrank K U
  · have hle : stepMass f V / 2 ≤ stepMass f V := half_le_self (prob_nonneg _)
    refine hle.trans (prob_mono (fun u hu => ⟨he u hu,?_⟩))
    rw [sampledSpan_cons]
    exact hr.trans (Submodule.finrank_mono le_sup_right)
  have hl := h U (by omega)
  have hle : stepMass f V / 2 ≤ stepMass f V - stepMass f U := by linarith
  refine hle.trans ((prob_sub _ _).trans (prob_mono ?_))
  rintro u ⟨hu,hout⟩
  refine ⟨he u hu,?_⟩
  rw [sampledSpan_cons]
  have hs : U < Submodule.span K {f u} ⊔ U :=
    lt_of_le_not_ge le_sup_right fun hh => hout ((Submodule.span_singleton_le_iff_mem _ _).mp
      (le_sup_left.trans hh))
  exact Nat.succ_le_of_lt (hi.trans_lt (Submodule.finrank_lt_finrank_of_lt hs))

theorem prob_ready (m : ℕ) (f : Ω → E) (V : Submodule K E)
    (h : ∀ U : Submodule K E, finrank K U < m → stepMass f U ≤ stepMass f V / 2) :
    (stepMass f V / 2)^m ≤ prob (Ready (sampledSpan K f (ι := Fin m)) m V) := by
  induction m with
  | zero =>
    have he : ∀ x : Fin 0 → Ω, Ready (sampledSpan K f) 0 V x :=
      fun _ => ⟨colSpace_le.mpr (fun i => Fin.elim0 i),Nat.zero_le _⟩
    rw [pow_zero,prob_congr (Q := fun _ => True) (fun x => iff_true_intro (he x)),prob_true]
  | succ j ih =>
    let e := (Equiv.prodComm (Fin j → Ω) Ω).trans (Fin.consEquiv (fun _ => Ω))
    let R := fun (x : Fin j → Ω) (u : Ω) =>
      Ready (sampledSpan K f) (j+1) V (Fin.cons u x)
    rw [pow_succ,← prob_equiv e (P := fun p => R p.1 p.2) (fun _ => Iff.rfl),prob_prod R]
    have hv : 0 ≤ stepMass f V := prob_nonneg _
    refine (mul_le_mul_of_nonneg_right
      (ih (fun U hU => h U (Nat.lt_succ_of_lt hU))) (div_nonneg hv (by norm_num))).trans ?_
    rw [prob_eq_mean,← mean_mul_const]
    apply mean_mono
    intro x
    by_cases hx : Ready (sampledSpan K f) j V x
    · rw [ind_of_true hx,one_mul]
      exact aux_successor (Nat.lt_succ_self j) f V h x hx
    · rw [ind_of_false hx,zero_mul]
      exact prob_nonneg _

end Bernoulli
