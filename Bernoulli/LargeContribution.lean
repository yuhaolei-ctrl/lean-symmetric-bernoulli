module

public import Bernoulli.HugeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negligible contribution of every column count above the logarithmic cutoff
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

variable {B : Sample (Fin n)}

theorem huge_share (B : Sample (Fin n)) :
    ind (Huge B) * (branchCount B:ℝ) ≤
      exp (0.54*n)*ind (Huge B) + 2^n * ind (Overflow B) := by
  by_cases h : Overflow B
  · rw [ind_of_true h,mul_one]
    refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (ind_nonneg _)) ?_
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (ind_le _)).trans
      (by exact_mod_cast branch_cap B)
  rw [ind_of_false h,mul_zero,add_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (ind_nonneg _)

theorem huge_weight :
    ∀ᶠ n : ℕ in atTop,
      mean (fun B : Sample (Fin n) => ind (Huge B) * (branchCount B:ℝ)) ≤ exp (-0.05*n) := by
  filter_upwards [range_eventual,Cube.scale_eventual,huge_tail] with n w ws hp
  refine (mean_mono huge_share).trans ?_
  rw [mean_add,mean_const_mul,mean_const_mul,← prob_eq_mean,← prob_eq_mean]
  have h1 := mul_le_mul_of_nonneg_left hp (exp_pos (0.54*n)).le
  have h2 := mul_le_mul_of_nonneg_left (overflow_bound w ws)
    (show 0 ≤ (2:ℝ)^n by positivity)
  rw [← exp_add,show 0.54*(n:ℝ)+ -(0.60*n) = -0.06*n by ring] at h1
  have ht : (2:ℝ)^n * exp (-0.95*n) ≤ exp (-0.2*n) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',
      log_pow,log_exp]
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  exact (add_le_add h1 (h2.trans ht)).trans (exp_merge w.n100 (by norm_num) (by norm_num))

def Above (u : ℕ) (B : Sample (Fin n)) := 2*floorCost n u ≤ log (branchCount B)

theorem above_split (u : ℕ) (B : Sample (Fin n)) :
    ind (Above u B) * shortCols B ≤
      ind (Middle u B) * shortCols B + ind (Huge B) * (branchCount B:ℝ) := by
  by_cases h : Huge B
  · rw [ind_of_true h,one_mul]
    exact le_add_of_nonneg_of_le (mul_nonneg (ind_nonneg _) (shortCols_nonneg _))
      ((mul_le_of_le_one_left (shortCols_nonneg _) (ind_le _)).trans (shortCols_le_branches B))
  have he : Middle u B ↔ Above u B :=
    and_iff_left (le_of_not_gt h)
  rw [he,ind_of_false h,zero_mul,add_zero]

theorem above_weight {D : ℕ} (hd : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let u := D * digits (digits n)
    mean (fun B : Sample (Fin n) => ind (Above u B) * shortCols B) ≤
      2 * exp (-floorCost n u) + exp (-0.05*n) := by
  filter_upwards [middle_eventual hd,huge_weight] with n hm hh
  let u := D * digits (digits n)
  refine (mean_mono (above_split u)).trans ?_
  rw [mean_add]
  exact add_le_add hm hh

end Edge

end Bernoulli.Profile
