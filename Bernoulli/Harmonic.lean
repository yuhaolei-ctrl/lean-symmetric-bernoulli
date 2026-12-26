module

public import Bernoulli.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic bound for the accumulated loss of a sequence of pivots
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter

noncomputable def fund (n l u j : ℕ) : ℝ :=
  j * (1 + 10^23 * length n (root l)) +
    300*n*exp (-(10*(u:ℝ))) * log ((j:ℝ)+1)

theorem capacity_charge (j n : ℕ) :
    capacity n j ≤ 3*(n:ℝ)*(log ((j:ℝ)+1+1)-log ((j:ℝ)+1)) := by
  have h1 : 1 / ((j:ℝ)+1+1) ≤ log ((j:ℝ)+1+1)-log ((j:ℝ)+1) := by
    rw [← log_div (by positivity) (by positivity)]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h2 : (j:ℝ)+1+1 ≤ 3*(max 1 j:ℕ) := by
    exact_mod_cast (show j+1+1 ≤ 3*max 1 j by omega)
  rw [capacity,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

theorem charge (n l u j : ℕ) :
    1 + fee n l u (capacity n j) + fund n l u j ≤ fund n l u (j+1) := by
  rw [fee,fund,fund,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right (capacity_charge j n) (exp_pos (-(10*(u:ℝ)))).le]

theorem moment_path (q : ℕ) [NeZero q] (w : Window n l u) (s : Safe n)
    (h : m+j = n) (hm : n ≤ 2*m) :
    moment q n l n 1 ≤ moment q n l m (j+1) * exp (fund n l u j) := by
  induction j generalizing m with
  | zero =>
    have he : m = n := by omega
    simp [he,fund]
  | succ j ih =>
    have hp : 0 ≤ moment q n l m (j+2) := le_trans (by norm_num) (moment_one _ _ _ _ _)
    refine (ih (m := m+1) (by omega) (by omega)).trans ?_
    refine (mul_le_mul_of_nonneg_right (moment_step q w s (by omega) hm j) (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (charge _ _ _ _)) hp

theorem decay (u : ℕ) : exp (-(10*(u:ℝ))) * ((2:ℝ)^u)^10 ≤ 1 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h1 := pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h u) 10
  refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_one_iff]
  push_cast
  linarith

theorem harmonic_cost (w : Window n l u) :
    (300*n*exp (-(10*(u:ℝ))) * log ((steps l:ℝ)+1)) * ((2:ℝ)^u)^3 ≤ (n:ℝ)/2 := by
  have hs : (steps l:ℝ) ≤ n := by exact_mod_cast (show steps l ≤ n by
    have := Size.path_short w; unfold steps; omega)
  have hl : log ((steps l:ℝ)+1) ≤ (2:ℝ)^u :=
    (log_le_log (by positivity) (add_le_add_left hs 1)).trans (w.log_upper.trans w.mid_real)
  have h1 : 600*((2:ℝ)^u)^4 ≤ ((2:ℝ)^u)^10 := by
    have hh := mul_le_mul_of_nonneg_right w.base (by positivity : 0 ≤ ((2:ℝ)^u)^4)
    have h2 := pow_le_pow_right₀ w.one (show (5:ℕ) ≤ 10 by decide)
    linarith only [hh,h2,show (0:ℝ) ≤ ((2:ℝ)^u)^4 by positivity]
  have h2 := mul_le_mul_of_nonneg_left hl (by positivity :
    0 ≤ (n:ℝ)*exp (-(10*(u:ℝ))) * ((2:ℝ)^u)^3)
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ (n:ℝ)*exp (-(10*(u:ℝ)))),mul_le_mul_of_nonneg_left (decay u)
      (Nat.cast_nonneg (α := ℝ) n)]

end Bernoulli.Profile
