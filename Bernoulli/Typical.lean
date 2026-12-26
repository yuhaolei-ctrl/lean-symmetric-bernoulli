module

public import Bernoulli.SparseDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-probability core events compatible with singular-extension estimates
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}

abbrev Property := (n : ℕ) → Sample (Fin n) → Prop
def Typical (P : Property) := Small (fun n => prob (fun B => ¬P n B))

variable {P Q : Property}

theorem Typical.and (hp : Typical P) (hq : Typical Q) :
    Typical (fun n B => P n B ∧ Q n B) := by
  refine (Small.add hp hq).weaken (Eventually.of_forall ?_)
  intro n
  refine (prob_mono ?_).trans (prob_or_le _ _)
  intro B h
  exact not_and_or.mp h

theorem Typical.imp (hp : Typical P)
    (h : ∀ᶠ n in atTop, ∀ B, P n B → Q n B) : Typical Q := by
  refine Small.weaken hp ?_
  filter_upwards [h] with n hn
  exact prob_mono fun B => mt (hn B)

theorem Typical.cut (hp : Typical P) :
    ∀ᶠ n in atTop, prob (fun B => ¬P n B) ≤ Transfer.cutoff n := Small.cut hp

theorem bounded_typical : Typical (fun _ B => Arc.Bounded B) := by
  refine Small.of_exp (by norm_num : (0:ℝ) < 60) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa only [Fintype.card_fin,neg_mul] using Arc.norm_tail (I := Fin n)

theorem linear_eventual (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ c*n :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually (eventually_ge_atTop _)

theorem robust_typical (hh : 0 < h) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < ε ∧
      Typical (fun _ B => Robust h ρ ε B) := by
  obtain ⟨δ,hd,hd',hc⟩ := choose_density (by norm_num : (0:ℝ) < 1/32)
    (by norm_num) (le_refl 1)
  obtain ⟨M,hp⟩ := precision_for hd hh
  obtain ⟨ρ,hρ,hρ',ht⟩ := detect_small hc hd' hh hp.pos
  have hM := hp.pos
  refine ⟨ρ,1/(M:ℝ)^2,hρ,hρ',by positivity,?_⟩
  refine (Small.add bounded_typical ht).weaken ?_
  filter_upwards [linear_eventual (half_pos hd) 2] with n hn
  refine (prob_mono ?_).trans (prob_or_le _ _)
  intro B he
  exact or_iff_not_imp_left.mpr (fun hb => detect_twin hp (not_not.mp hb) hh hn he)

end Bernoulli.Gap
