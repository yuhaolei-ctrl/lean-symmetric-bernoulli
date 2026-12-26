module

public import Bernoulli.ShiftedMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nondegeneracy and exclusion of excessive integral indices
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

namespace Zone
variable (wz : Zone n l u)
include wz

theorem huge : 10^400 ≤ n :=
  wz.power.trans ((wz.room (i := 0) (by decide)).trans (Nat.div_le_self _ _))

theorem exponential_rate :
    (1/2:ℝ)^((n+1)/549755813888) ≤ exp (-(3*band n u 1)) := by
  have hn : (n:ℝ) ≤ 10^13 * (((n+1)/549755813888:ℕ):ℝ) := by
    have := wz.huge
    exact_mod_cast (show n ≤ 10^13 * ((n+1)/549755813888) by omega)
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  have h2 : 10^15 * band n u 1 ≤ n := by
    rw [← show band n u 0 = (n:ℝ) by simp [band,floorCost],← band_gap n u 0,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      ((by decide : 10^15 ≤ 10^400).trans wz.power)) (band_pos _ _ _)
  linarith only [h2,hn,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) ((n+1)/549755813888)),band_pos n u 1]

theorem shifted_det (c : Fin n → ℤ) (d : ℤ) :
    prob (fun B => (framed c d B).det = 0) ≤ exp (-band n u 1) := by
  have := wz.huge
  apply framed_det_le
  intro T hs
  refine (shifted_singular_finite (by omega) T hs).trans ?_
  rw [Nat.cast_add,Nat.cast_one,← mul_assoc]
  have hh : (n:ℝ)+1 ≤ exp (band n u 1) := (log_le_iff_le_exp (by positivity)).mp
    (wz.band_log (by decide))
  have he : (5:ℝ) ≤ exp (band n u 1) := by
    linarith only [add_one_le_exp (band n u 1),wz.big_band (i := 1) (by decide)]
  refine (mul_le_mul (mul_le_mul hh he (by norm_num) (by positivity)) wz.exponential_rate
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem excessive :
    (144 * exp 17) / √(limit n u:ℝ) ≤ exp (-band n u 31) := by
  have h : 0 < (limit n u:ℝ) := by exact_mod_cast (by have := wz.limit_large; omega :
    0 < limit n u)
  rw [div_le_iff₀ (by positivity),← log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    log_exp,log_exp,Real.log_sqrt h.le]
  linarith only [wz.log_limit,wz.big_band (i := 31) (by decide),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 144)]

end Zone

end Bernoulli.Frame
