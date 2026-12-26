module

public import Bernoulli.DeletionCost
public import Bernoulli.LargeContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the number of branches on an arbitrary set of rare cores
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}

theorem above_branch (u : ℕ) (B : Sample (Fin n)) :
    ind (Above u B) * (branchCount B:ℝ) ≤
      ind (Middle u B) * (branchCount B:ℝ)^16 + ind (Huge B) * (branchCount B:ℝ) := by
  by_cases h : Huge B
  · rw [ind_of_true h,one_mul]
    exact le_add_of_nonneg_of_le (mul_nonneg (ind_nonneg _) (by positivity))
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (ind_le _))
  have he : Middle u B ↔ Above u B := and_iff_left (le_of_not_gt h)
  rw [he,ind_of_false h,zero_mul,add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
  by_cases hz : branchCount B = 0
  · simp [hz]
  exact le_self_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hz) (by decide)

theorem cutoff_charge (u : ℕ) (E : Sample (Fin n) → Prop) :
    charge E ≤ exp (2*floorCost n u) * prob E +
      mean (fun B => ind (Above u B) * (branchCount (B : Sample (Fin n)):ℝ)) := by
  rw [charge,prob_eq_mean,← mean_const_mul,← mean_add]
  apply mean_mono
  intro B
  by_cases h : Above u B
  · rw [ind_of_true h,one_mul]
    exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (ind_nonneg _))
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (ind_le _))
  rw [ind_of_false h,zero_mul,add_zero,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (ind_nonneg _)
  by_cases hz : branchCount B = 0
  · rw [hz,Nat.cast_zero]
    exact (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity)).mp (not_le.mp h).le

theorem charge_tail (h : Window n l u) (s : Safe n)
    (hh : mean (fun B : Sample (Fin n) => ind (Huge B) * (branchCount B:ℝ)) ≤ exp (-0.05*n))
    (he : prob E ≤ exp (-(3*floorCost n u))) :
    charge E ≤ 3*exp (-floorCost n u) + exp (-0.05*n) := by
  have ha := mean_mono (above_branch (n := n) u)
  rw [mean_add] at ha
  refine (cutoff_charge u E).trans ((add_le_add
    (mul_le_mul_of_nonneg_left he (exp_pos _).le)
    (ha.trans (add_le_add (middle_moment h s) hh))).trans ?_)
  rw [← exp_add,show 2*floorCost n u + -(3*floorCost n u) = -floorCost n u by ring]
  exact le_of_eq (by ring)

end Bernoulli.Transfer
