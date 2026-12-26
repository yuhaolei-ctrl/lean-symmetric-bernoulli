module

public import Bernoulli.ExchangeRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single replacement with specified corner labels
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

omit [Fintype I] [DecidableEq I] in
theorem lower_at (D : Sample I) (r : I → Bool) (f : Bool) :
    intBits (singleSample D r f) = lowerBlock D r (pick 1 f) :=
  intBits_border D r f

theorem tail_weaken (h : i ≤ j) :
    exp (-band n u i) ≤ exp (-band n u j) :=
  exp_le_exp.mpr (neg_le_neg (band_anti h))

theorem unprepared (hz : Zone n l u) (f : Bool) :
    cost (n := n) (fun D r _ => ¬ Prepared u l D r (pick 1 f)) ≤ 4*exp (-band n u 34) := by
  have h1 : cost (n := n) (fun D _ _ => ¬ Cloud u l D) ≤ 2*exp (-band n u 34) := by
    simp only [cost,prob_eq_mean,mean_const]
    rw [← prob_eq_mean]
    exact (cloud_loss hz).trans (mul_le_mul_of_nonneg_left
      (tail_weaken (by decide : 2 ≤ 34)) (by positivity))
  have h2 : cost (n := n) (fun D r _ => ¬datum n u (lowerBlock D r (pick 1 f))) ≤
      2*exp (-band n u 34) := by
    simp only [cost,prob_eq_mean,mean_const,← lower_at]
    refine (single_mean (fun A : Sample (Unit ⊕ Fin n) =>
      ind (¬ datum n u (intBits A))) (fun _ => ind_nonneg _) f).trans ?_
    rw [← prob_eq_mean]
    exact mul_le_mul_of_nonneg_left hz.datum_tail (by norm_num)
  refine le_trans (cost_mono ?_) ((cost_or _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  exact fun _ _ _ h => or_iff_not_imp_left.mpr fun h1 h2 => h ⟨not_not.mp h1,h2⟩

def Rejected (H : Columns n) (u l : ℕ) (d a b c e : ℤ) (D : Sample (Fin n)) (r t : Fin n → Bool) :=
  ¬Prepared u l D r d ∨ (∃ s, Degenerate D r s t d a b c e) ∨ ∃ s, Missing H D r s t d a b c e

theorem rejected_cost (hz : Zone n l u) (hh : cost H ≤ exp (-(5*band n u 1)))
    (f : Bool) (a b c e : ℤ) :
    cost (Rejected H u l (pick 1 f) a b c e) ≤ exp (-band n u 35) := by
  let d := pick (1:ℤ) f
  have h1 := unprepared hz f
  have h2 := degenerate_cost hz (by have := hz.huge; omega) d a b c e
  have h3 := (missing_cost hz H d a b c e).trans
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ expense n u from (exp_pos _).le))
  refine le_trans (cost_mono ?_) ((cost_or _ _).trans
    ((add_le_add h1 ((cost_or _ _).trans (add_le_add h2 h3))).trans ?_))
  · intro D r t h
    by_cases hp : Prepared u l D r d
    · exact Or.inr ((h.resolve_left (not_not.mpr hp)).imp (And.intro hp) (And.intro hp))
    exact Or.inl hp
  have h4 : expense n u * exp (-(5*band n u 1)) ≤ exp (-band n u 1) := by
    rw [expense,← exp_add,exp_le_exp]
    linarith only [band_pos n u 1]
  linarith only [h4,trouble_loss hz,reverse_loss hz,tail_weaken (n := n) (u := u)
    (by decide : 1 ≤ 34),hz.absorb_const (i := 34) (by decide),exp_pos (-band n u 34)]

end Bernoulli.Exchange
