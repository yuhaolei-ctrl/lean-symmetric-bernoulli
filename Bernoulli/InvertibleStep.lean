module

public import Bernoulli.DegenerateStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of reversing a nonsingular exchange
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

def Missing (H : Columns n) (D : Sample (Fin n)) (r s t : Fin n → Bool) (d a b c e : ℤ) :=
  (block D r s d a b).det ≠ 0 ∧ H D r s ∧
  SecondChoice D (lowerBlock D r d) (block D r s d a b) c e t

theorem missing_one (hz : Zone n l u) (H : Columns n) (D : Sample (Fin n)) (r : Fin n → Bool)
    (d a b c e : ℤ) :
    prob (fun t => Prepared u l D r d ∧ ∃ s, Missing H D r s t d a b c e) ≤
      expense n u * prob (H D r) := by
  by_cases hp : Prepared u l D r d
  · refine (prob_mono fun _ h => h.2).trans ((prob_replace
      (fun s t => Missing H D r s t d a b c e)).trans ?_)
    have hh (s : Fin n → Bool) :
        prob (fun t => Missing H D r s t d a b c e) ≤ expense n u / 2^n * ind (H D r s) := by
      refine prob_pay _ _ (fun _ h => h.2.1) ?_
      intro _
      by_cases hd : (block D r s d a b).det ≠ 0
      · exact (prob_mono fun _ h => h.2.2).trans (second_price hz hp.1 rfl hp.2 rfl hd c e)
      rw [prob_of_empty (fun _ h => hd h.1)]
      unfold expense
      positivity
    refine (mul_le_mul_of_nonneg_left (mean_mono hh) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
    rw [mean_const_mul,← prob_eq_mean,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [prob_of_empty (fun _ h => hp h.1)]
  exact mul_nonneg (exp_pos _).le (prob_nonneg _)

theorem missing_cost (hz : Zone n l u) (H : Columns n) (d a b c e : ℤ) :
    cost (fun D r t => Prepared u l D r d ∧ ∃ s, Missing H D r s t d a b c e) ≤
      expense n u * cost H := by
  unfold cost
  rw [← mean_const_mul]
  apply mean_mono
  intro D
  rw [← mean_const_mul]
  exact mean_mono fun r => missing_one hz H D r d a b c e

end Bernoulli.Exchange
