module

public import Bernoulli.PartialKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding all rich null vectors outside the two special rows
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}

def output (z : K × K) : Twice I → K := Reverse.attach z.1 (Reverse.attach z.2 0)

omit [DecidableEq I] in
theorem exists_output (hv : Vanish A v) : ∃ z, binary K A *ᵥ v = output z := by
  refine ⟨((binary K A *ᵥ v) right,(binary K A *ᵥ v) left),?_⟩
  funext i
  rcases i with _|(_|i)
  · rfl
  · rfl
  exact hv i

def Trouble (m : ℕ) (A : Sample (Twice I)) := Distinct A ∧ ∃ w : Twice I → ℝ, w ≠ 0 ∧
    Vanish A w ∧ (1/2:ℝ)^(2*m) ≤ collision (walk w univ)

variable [Fact q.Prime]

def ForOutput (m : ℕ) (z : ZMod q × ZMod q) (A : Sample (Twice I)) :=
  ∃ v : Twice I → ZMod q, 2 < #(active v) ∧ Rich m v ∧ binary (ZMod q) A *ᵥ v = output z

theorem one_output (h : FieldRange q m) (hn : 2*seedSize m ≤ Fintype.card (Twice I) / 128)
    (z : ZMod q × ZMod q) :
    prob (ForOutput (I := I) m z) ≤ (9/20:ℝ)^Fintype.card (Twice I) +
      (1/4:ℝ)^Fintype.card (Twice I) := by
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (affine_sparse_three h.two_ne 0 (output z))
      (rich_dense_bound h hn 0 (output z))))
  apply prob_mono
  rintro A ⟨v,hv,hr,he⟩
  rcases le_or_gt #(active v) (Fintype.card (Twice I) / 128) with ha|ha
  · exact Or.inl ⟨v,by rw [add_zero,he],hv,ha⟩
  · exact Or.inr ⟨v,ha,hr,by rw [add_zero,he]⟩

theorem rich_tail (h : FieldRange q m) (hn : 2*seedSize m ≤ Fintype.card (Twice I) / 128) :
    prob (Trouble (I := I) m) ≤ (q:ℝ)^2*((9/20:ℝ)^Fintype.card (Twice I) +
      (1/4:ℝ)^Fintype.card (Twice I)) := by
  have hh := prob_union_le univ (ForOutput (I := I) (q := q) m) _
    (fun z _ => one_output h hn z)
  rw [card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,← sq] at hh
  refine le_trans (prob_mono ?_) hh
  rintro A ⟨ha,w,hw,hv,hr⟩
  obtain ⟨v,hv',hc,hh⟩ := reduce_vanish (q := q) hv hw
  obtain ⟨z,hz⟩ := exists_output hh
  exact ⟨z,mem_univ _,v,three ha hh hv',hr.trans hc,hz⟩

end Bernoulli.Exchange
