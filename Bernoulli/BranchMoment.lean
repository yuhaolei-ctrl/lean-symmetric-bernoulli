module

public import Bernoulli.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper tail with prescribed polylogarithmic lower endpoint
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

noncomputable def floorCost (n u : ℕ) := (n:ℝ) / 2^u

theorem floor_nonneg (n u : ℕ) : 0 ≤ floorCost n u := by unfold floorCost; positivity

theorem floor_le (w : Window n l u) : floorCost n u ≤ n :=
  div_le_self (Nat.cast_nonneg _) w.one

theorem floor_low (w : Window n l u) : allowance n u ≤ floorCost n u :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (le_self_pow₀ w.one (by decide))

theorem floor_high (h : Large u B) : 2*floorCost n u ≤ clip B := by
  rw [floorCost,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact h

noncomputable def clipMass (u : ℕ) (B : Sample (Fin n)) :=
  ind (Large u B) * exp (16 * clip B)

theorem clip_mass_le (w : Window n l u) (B : Sample (Fin n)) :
    clipMass u B ≤
      exp (-(2 * floorCost n u)) * wage n l (W (nullGroup (full n) B) 1) +
      exp (16*(n:ℝ)) * ind (BranchExcess l u B) := by
  have h1 := mul_nonneg (exp_pos (-(2 * floorCost n u))).le
    (wage_pos n l (W (nullGroup (full n) B) 1)).le
  have h2 := mul_nonneg (exp_pos (16*(n:ℝ))).le (ind_nonneg (BranchExcess l u B))
  by_cases h : Large u B
  · rw [clipMass,show ind (Large u B) = 1 by simp [h],one_mul]
    by_cases he : BranchExcess l u B
    · apply le_add_of_nonneg_of_le h1
      rw [show ind (BranchExcess l u B) = 1 by simp [he],mul_one,exp_le_exp]
      exact mul_le_mul_of_nonneg_left (clip_le _) (by norm_num)
    apply le_add_of_le_of_nonneg _ h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (clip_pivot w h he) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [floor_high h,clip_nonneg B]
  rw [clipMass,show ind (Large u B) = 0 by simp [h],zero_mul]
  exact add_nonneg h1 h2

theorem branch_moment (w : Window n l u) (s : Safe n) :
    mean (clipMass (n := n) u) ≤ 2 * exp (-floorCost n u) := by
  refine (mean_mono (clip_mass_le w)).trans ?_
  rw [mean_add,mean_const_mul,mean_const_mul,← prob_eq_mean,two_mul (exp _)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (uniform_moment (full n) w s) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [floor_low w]
  · refine (mul_le_mul_of_nonneg_left (excess_small w) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [floor_le w,Size.npos w]

theorem branch_tail (w : Window n l u) (s : Safe n)
    {z : ℝ} (hz : 2 * floorCost n u ≤ z) (hc : z ≤ length n start) :
    prob (fun B : Sample (Fin n) => z ≤ log (branchCount B)) ≤
      2 * exp (-(floorCost n u + 16*z)) := by
  let P := fun B : Sample (Fin n) => z ≤ log (branchCount B)
  have he (B : Sample (Fin n)) : ind (P B) * exp (16*z) ≤ clipMass u B := by
    by_cases h : P B
    · have hh : z ≤ clip B := le_min h hc
      have hl : Large u B := by
        rw [floorCost,← mul_div_assoc,div_le_iff₀ (by positivity)] at hz
        exact hz.trans (mul_le_mul_of_nonneg_right hh (by positivity))
      rw [clipMass,show ind (P B) = 1 by simp [h],
        show ind (Large u B) = 1 by simp [hl],one_mul,one_mul,exp_le_exp]
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    rw [show ind (P B) = 0 by simp [h],zero_mul]
    exact mul_nonneg (ind_nonneg _) (exp_pos _).le
  have hh := (mean_mono he).trans (branch_moment w s)
  rw [mean_mul_const,← prob_eq_mean] at hh
  rw [show -(floorCost n u+16*z) = -floorCost n u -16*z by ring,
    exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact hh

end Bernoulli.Profile
