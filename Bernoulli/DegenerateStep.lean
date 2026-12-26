module

public import Bernoulli.ChangeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse multiplicities for a singular replacement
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

def Prepared (u l : ℕ) (D : Sample (Fin n)) (r : Fin n → Bool) (d : ℤ) :=
  Cloud u l D ∧ datum n u (lowerBlock D r d)

def Degenerate (D : Sample (Fin n)) (r s t : Fin n → Bool) (d a b c e : ℤ) :=
  Distinct (shell D r s) ∧ (block D r s d a b).det = 0 ∧
  FirstChoice D (lowerBlock D r d) a s ∧
  ∀ w : Twice (Fin n) → ℝ, over (block D r s d a b) *ᵥ w = 0 → Orthogonal w c e t

theorem degenerate_point (D : Sample (Fin n)) (r s : Fin n → Bool) (d a b c e : ℤ) (m : ℕ) :
    prob (fun t => Degenerate D r s t d a b c e) ≤ ind (Trouble m (shell D r s)) +
      (4*(1/2:ℝ)^m) * ind (FirstChoice D (lowerBlock D r d) a s) := by
  by_cases ht : Trouble m (shell D r s)
  · rw [ind_of_true ht]
    exact (prob_le_one _).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (ind_nonneg _)))
  rw [ind_of_false ht,zero_add]
  refine prob_pay _ _ (fun _ h => h.2.2.1) ?_
  intro _
  by_cases hd : Distinct (shell D r s) ∧ (block D r s d a b).det = 0
  · exact (prob_mono fun _ h => h.2.2.2).trans (orthogonal_bound hd.1 ht hd.2 c e)
  rw [prob_of_empty (fun _ h => hd ⟨h.1,h.2.1⟩)]
  positivity

theorem degenerate_one (hz : Zone n l u) (D : Sample (Fin n)) (r : Fin n → Bool)
    (d a b c e : ℤ) (m : ℕ) :
    prob (fun t => Prepared u l D r d ∧ ∃ s, Degenerate D r s t d a b c e) ≤
      (2:ℝ)^n * prob (fun s => Trouble m (shell D r s)) + 4*(1/2:ℝ)^m*expense n u := by
  by_cases hp : Prepared u l D r d
  · refine (prob_mono fun _ h => h.2).trans ((prob_replace
      (fun s t => Degenerate D r s t d a b c e)).trans ?_)
    refine (mul_le_mul_of_nonneg_left
      (mean_mono fun s => degenerate_point D r s d a b c e m) (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_
    rw [mean_add,mean_const_mul,← prob_eq_mean,← prob_eq_mean,mul_add]
    refine add_le_add le_rfl ?_
    have h1 := first_price hz hp.1 rfl hp.2 a
    rw [← mul_assoc,mul_comm ((2:ℝ)^n),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h1) (by positivity)
  rw [prob_of_empty (fun _ h => hp h.1)]
  exact add_nonneg (mul_nonneg (by positivity) (prob_nonneg _))
    (mul_nonneg (by positivity) (exp_pos _).le)

theorem degenerate_cost (hz : Zone n l u) (hn : 68719476736 ≤ n) (d a b c e : ℤ) :
    cost (n := n) (fun D r t => Prepared u l D r d ∧ ∃ s, Degenerate D r s t d a b c e) ≤
      8*(94/100:ℝ)^n + 4*(1/2:ℝ)^(linearBits n)*expense n u := by
  refine le_trans (mean_mono (fun D => mean_mono (fun r =>
    degenerate_one hz D r d a b c e (linearBits n)))) ?_
  simp only [mean_add,mean_const_mul,mean_const]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left (shell_trouble hn) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
  rw [mul_left_comm,← mul_pow]
  norm_num

end Bernoulli.Exchange
