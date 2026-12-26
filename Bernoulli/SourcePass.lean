module

public import Bernoulli.SourceBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The initial exceptional set and admissible exchanges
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
open Filter
set_option exponentiation.threshold 3000
variable {N : ℕ}
variable {v' v₀ : ℕ} {U : Sample (Twice (Fin n))} {j : Twice (Fin n)}
variable {Y Z : Twice (Fin n) → ℝ}
variable {v t' : ℕ} {f g : Bool}

structure Pass (H : Columns n) (l u v : ℕ) (U : Sample (Twice (Fin n))) : Prop where
  inv : ¬BitSingular U
  clean : ¬Anomaly n U
  ready : ¬TwiceFault H l u v (baseData U).1 (baseData U).2.1 (baseData U).2.2
  accepted : Outside H (baseData U)

theorem pass_exists (h : Tower n l u v t') (hq : QuadRate (n+2)) :
    ∃ H : Columns n, Terminal t' H ∧
      prob (fun U => ¬BitSingular U ∧ ¬Pass H l u v U) ≤ exp (-band n u 37) := by
  obtain ⟨H,hH,hf⟩ := two_steps h
  refine ⟨H,hH,?_⟩
  have he := (hH false false 0 (by rw [abs_zero]; exact Int.natCast_nonneg _)).rare
  simp only [Outside,not_not] at he
  rw [← cost_base H] at he
  have ht : cost H ≤ exp (-band n u 36) := by
    refine he.trans (exp_le_exp.mpr (neg_le_neg (band_compare (by omega) ?_)))
    have := h.uv
    have := h.vt
    omega
  have h1 := (base_prob H).le.trans ht
  have h2 := (base_prob (TwiceFault H l u v)).le.trans hf
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add (anomaly_cost h.first hq)
    ((prob_or_le _ _).trans (add_le_add h2 h1))).trans ?_))
  · rintro U ⟨hu,hn⟩
    by_contra! hh
    exact hn ⟨hu,hh.1,hh.2.1,hh.2.2⟩
  linarith only [h.first.absorb_const (i := 36) (by decide),exp_pos (-band n u 36)]

theorem Pass.prepare (h : Pass H l u v U) (f : Bool) :
    Prepared u l (baseData U).1 (baseData U).2.1 (pick 1 f) :=
  prepared_of h.ready f

theorem Pass.core_inv (h : Pass H l u v U) : ¬BitSingular (baseData U).1 :=
  (h.prepare false).1.1

theorem Pass.finite (h : Pass H l u v U) (ht : Terminal t' H) :
    Finite {L // Complete (intBits U) L} := by
  have ha : |pick (1:ℤ) (mutualBit U)| ≤ (Reverse.radius n:ℤ) := by
    have hi : 0 < Reverse.radius n := by unfold Reverse.radius; positivity
    cases mutualBit U
    · rw [show pick (1:ℤ) false = 0 from rfl,abs_zero]; exact Int.natCast_nonneg _
    rw [show pick (1:ℤ) true = 1 from rfl,abs_one]
    exact_mod_cast hi
  rw [base_corner]
  exact (ht _ _ _ ha).finite _ h.accepted

end Bernoulli.Exchange
