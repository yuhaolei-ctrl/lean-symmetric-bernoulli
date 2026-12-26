module

public import Bernoulli.ExchangeScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two consecutive replacements with a common terminal condition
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
variable {Λ : Type} [Fintype Λ] {X : Ω → Mat I} {Y : Λ → Mat J}
variable {F G : ℝ} {R : Ω → Prop}
variable {v' l' t' u' : ℕ}

def spin (H : Columns n) : Columns n := fun D r s => H D s r

def TwiceFault (H : Columns n) (l u v : ℕ) : Columns n :=
  Fault (spin (Fault H v l)) u l

theorem two_steps {v t : ℕ} (h : Tower n l u v t) :
    ∃ H : Columns n, Terminal t H ∧ cost (TwiceFault H l u v) ≤ exp (-band n u 36) := by
  obtain ⟨H,hH,he⟩ := terminal_exists h.last
  refine ⟨H,hH,fault_cost h.first ?_⟩
  have huv := h.uv
  have hvt := h.vt
  unfold spin
  rw [cost_swap (Fault H v l)]
  exact (fault_cost h.next (he.trans (rate_change h.last (by omega) (by omega)))).trans
    (rate_change h.next le_rfl (by omega))

def Attempt (D : Sample (Fin n)) (r s t : Fin n → Bool) (d a b c e : ℤ) :=
  ((block D r s d a b).det = 0 → Degenerate D r s t d a b c e) ∧
  ((block D r s d a b).det ≠ 0 →
    SecondChoice D (lowerBlock D r d) (block D r s d a b) c e t)

theorem success (h : ¬Fault H u l D r t) {f g : Bool}
    (ha : |a| ≤ (Reverse.radius n:ℤ)) (hc : |c| ≤ (Reverse.radius n:ℤ))
    (he : |e| ≤ (Reverse.radius n:ℤ))
    (hs : Attempt D r s t (pick 1 f) a (pick 1 g) c e) :
    (block D r s (pick 1 f) a (pick 1 g)).det ≠ 0 ∧ ¬H D r s := by
  have hh := no_fault h f g ha hc he
  have hn : (block D r s (pick 1 f) a (pick 1 g)).det ≠ 0 :=
    fun hd => hh (Or.inr (Or.inl ⟨s,hs.1 hd⟩))
  exact ⟨hn,fun hm => hh (Or.inr (Or.inr ⟨s,hn,hm,hs.2 hn⟩))⟩

end Bernoulli.Exchange
