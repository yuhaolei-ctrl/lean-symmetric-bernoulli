module

public import Bernoulli.BranchMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The middle range makes a negligible contribution to the weighted count
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter
variable {B : Sample (Fin n)}

def Middle (u : ℕ) (B : Sample (Fin n)) :=
  2*floorCost n u ≤ log (branchCount B) ∧ log (branchCount B) ≤ length n start

theorem middle_le (B : Sample (Fin n)) (u : ℕ) :
    ind (Middle u B) * (branchCount B:ℝ)^16 ≤ clipMass u B := by
  by_cases h : Middle u B
  · have he : clip B = log (branchCount B) := min_eq_left h.2
    have hl : Large u B := by
      have ht := h.1
      rw [floorCost,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
      rwa [Large,he]
    rw [clipMass,show ind (Middle u B) = 1 by simp [h],
      show ind (Large u B) = 1 by simp [hl],one_mul,one_mul,he]
    by_cases hz : branchCount B = 0
    · rw [hz,Nat.cast_zero,zero_pow (by decide : (16:ℕ) ≠ 0)]
      exact (exp_pos _).le
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    norm_num
  rw [show ind (Middle u B) = 0 by simp [h],zero_mul]
  exact mul_nonneg (ind_nonneg _) (exp_pos _).le

theorem middle_moment (w : Window n l u) (s : Safe n) :
    mean (fun B : Sample (Fin n) => ind (Middle u B) * (branchCount B:ℝ)^16) ≤
      2 * exp (-floorCost n u) :=
  (mean_mono fun B => middle_le B _).trans (branch_moment w s)

theorem middle_weight (w : Window n l u) (s : Safe n) :
    mean (fun B : Sample (Fin n) => ind (Middle u B) * shortCols B) ≤
      2 * exp (-floorCost n u) := by
  refine le_trans (mean_mono ?_) (middle_moment w s)
  intro B
  refine mul_le_mul_of_nonneg_left ((shortCols_le_branches B).trans ?_) (ind_nonneg _)
  by_cases h : branchCount B = 0
  · simp [h]
  exact le_self_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero h) (by decide)

theorem middle_eventual {D : ℕ} (hd : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let u := D * digits (digits n)
    mean (fun B : Sample (Fin n) => ind (Middle u B) * shortCols B) ≤
      2 * exp (-floorCost n u) := by
  filter_upwards [window_eventual hd,safe_eventual] with n w s
  exact middle_weight w s

end Bernoulli.Profile
