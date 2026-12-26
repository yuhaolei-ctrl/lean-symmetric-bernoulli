module

public import Bernoulli.SmallCosts
public import Bernoulli.RetainedPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the pass condition from the qualified completion estimate
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}
open Bernoulli.Frame Exchange
set_option exponentiation.threshold 3000
open Plane
variable {K : ℝ}

def opening (n : ℕ) := 100000 * heights n

def Eligible (K : ℝ) (p : PairRow n) :=
  Qualified K p.1 p.2 ∧ Light p.1 p.2

theorem idx_card (n : ℕ) : Fintype.card (Idx n) = n+2 := by
  simp only [Idx,Twice,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

theorem eligible_split (K : ℝ) (H : Columns n) (l u v : ℕ) :
    prob (Eligible (n := n) K) ≤ prob (RetainedPair H l u v K) +
      prob (OnSet fun A => ¬BitSingular A ∧ ¬Pass H l u v A) := by
  refine le_trans (prob_mono ?_) (prob_or_le _ _)
  rintro ⟨A,w⟩ ⟨hq,hL⟩
  by_cases hp : Pass H l u v A
  · exact Or.inl ⟨hp,hq⟩
  exact Or.inr ⟨⟨hq.fits.1,hp⟩,hL⟩

theorem eligible_cost :
    ∀ᶠ n in atTop, ∀ K : ℝ, Budget n K →
      prob (Eligible (n := n) K) ≤ (1/2:ℝ)^(n+3) *
        (retainedPrice n (digits n) (opening n) K + 1) := by
  filter_upwards [tower_eventual,quad_eventual,(tendsto_add_atTop_nat 2).eventually rare_deletion,
    eventually_ge_atTop 2] with n h hq hr hn K hk
  obtain ⟨H,ht,he⟩ := pass_exists h hq
  have hp := hr (Idx n) (idx_card n) _ (he.trans (first_two hn))
  refine (eligible_split K H (digits n) (opening n) (1000*heights n)).trans ?_
  rw [mul_add]
  exact add_le_add (retained_bound h hk ht)
    (hp.trans (mul_le_mul_of_nonneg_left (tariff_le _) (by positivity)))

abbrev Triple (n : ℕ) := Unit ⊕ Idx n

def Ready (K : ℝ) (A : Sample (Triple n)) :=
  Eligible K (core A,headRow A)

theorem ready_cost :
    ∀ᶠ n in atTop, ∀ K : ℝ, Budget n K →
      prob (Ready (n := n) K) ≤ (1/2:ℝ)^(n+3) *
        (retainedPrice n (digits n) (opening n) K + 1) := by
  filter_upwards [eligible_cost] with n hh K hk
  rw [prob_equiv (borderEquiv (Idx n)) (P := Ready K) (Q := Eligible K) (fun _ => Iff.rfl)]
  exact hh K hk

end Bernoulli.Transfer
