module

public import Bernoulli.DoubleMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the second moment at two column-count thresholds
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

variable {B : Sample (Fin n)}

theorem share_one (B : Sample (Fin n)) : share B ≤ 1 := (share_prob B).le.trans (prob_le_one _)

theorem share_nonneg (B : Sample (Fin n)) : 0 ≤ share B := by unfold share; positivity

theorem short_length (n : ℕ) : length n start ≤ 0.01*n := by
  have hs : 100 ≤ (start:ℝ)^16 := by
    refine le_trans ?_ (le_self_pow₀ (Nat.one_le_cast.mpr start_pos)
      (by decide : (16:ℕ) ≠ 0))
    exact_mod_cast (show 100 ≤ start by decide)
  linarith only [mul_le_mul_of_nonneg_right hs (length_nonneg n start),product_length start_pos n]

theorem share_sq {c d : ℝ} (hc : log (branchCount B) ≤ c*n)
    (hd : 2*(c-log 2) ≤ d) : share B ^ 2 ≤ exp (d*n) := by
  by_cases hb : branchCount B = 0
  · rw [share,hb,Nat.cast_zero,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact (exp_pos _).le
  rw [share,← log_le_iff_le_exp (by positivity),log_pow,log_div (by positivity) (by positivity),
    log_pow,Nat.cast_ofNat]
  linarith only [hc,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]

theorem share_split (B : Sample (Fin n)) :
    share B ^ 2 ≤ exp (-1.3*n) + exp (-0.30*n) * ind (Huge B) + ind (Overflow B) := by
  by_cases h : Overflow B
  · rw [ind_of_true h]
    exact le_add_of_nonneg_of_le (add_nonneg (exp_pos _).le
      (mul_nonneg (exp_pos _).le (ind_nonneg _)))
        (pow_le_one₀ (share_nonneg _) (share_one _))
  rw [ind_of_false h,add_zero]
  by_cases hh : Huge B
  · rw [ind_of_true hh,mul_one]
    have he : log (branchCount B) ≤ 0.54*n := by
      have hp := (length_nonneg n start).trans_lt hh
      have hx : branchCount B ≠ 0 := fun h0 => by
        rw [h0,Nat.cast_zero,log_zero] at hp
        exact hp.false
      exact (log_le_iff_le_exp (by positivity)).mpr (le_of_not_gt h)
    exact le_add_of_nonneg_of_le (exp_pos _).le (share_sq he (by linarith only [log_two_gt_d9]))
  rw [ind_of_false hh,mul_zero,add_zero]
  exact share_sq ((le_of_not_gt hh).trans (short_length n)) (by linarith only [log_two_gt_d9])

theorem second_share (w : Range n l u) (ws : Cube.Scale n l u) {a : ℝ}
    (ha : a ≤ 0.5) (hp : prob (Huge (n := n)) ≤ exp (-(a*n))) :
    mean (fun B : Sample (Fin n) => share B ^ 2) ≤ exp (-(a+0.28)*n) := by
  refine (mean_mono share_split).trans ?_
  rw [mean_add,mean_add,mean_const,mean_const_mul,← prob_eq_mean,← prob_eq_mean]
  have ht := mul_le_mul_of_nonneg_left hp (exp_pos (-0.30*n)).le
  rw [← exp_add,show -0.30*(n:ℝ)+ -(a*n) = -(a+0.30)*n by ring] at ht
  have he := (add_le_add le_rfl ht).trans (exp_merge (a := -1.3) (c := -(a+0.29))
    w.n100 (by linarith only [ha]) (by linarith))
  exact (add_le_add he (overflow_bound w ws)).trans
    (exp_merge w.n100 (by linarith) (by linarith only [ha]))

end Edge

end Bernoulli.Profile
