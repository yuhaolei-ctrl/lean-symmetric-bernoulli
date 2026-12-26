module

public import Bernoulli.PivotLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A saving in the logarithm of the column count
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

theorem log_resolution (l : ℕ) :
    log (resolution l) = log (Freq l) + 4*l*log 2 := by
  simp only [resolution,Freq,Nat.cast_pow,log_pow]
  push_cast
  ring

theorem freq_lower (l : ℕ) : 5*10^12*(l:ℝ) ≤ log (Freq l) := by
  rw [Freq,Nat.cast_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) l),
    Nat.cast_nonneg (α := ℝ) l]

namespace Scale

variable (w : Scale n l u)
include w

theorem reports_le : (#(reports n l):ℝ) ≤ exp (30*l) := by
  have hc : #(reports n l) ≤ (2*allowance n+1)^2 := by
    refine card_image_le.trans ?_
    rw [card_product,card_box,sq]
  have ht : 2*allowance n+1 ≤ 2^(6+l*4) := by
    have h₁ : n^4 ≤ 2^(l*4) := by rw [pow_mul]; exact Nat.pow_le_pow_left w.window.hi.le _
    have h₂ := Nat.two_pow_pos (l*4)
    rw [allowance,radius,pow_add]
    rw [show n*(16*n^3)=16*n^4 by ring]
    omega
  have hh := hc.trans (Nat.pow_le_pow_left ht 2)
  rw [← pow_mul] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [← log_le_iff_le_exp (by positivity)]
  refine (log_power_upper _).trans ?_
  push_cast
  linarith only [w.hl]

theorem net_le {U : Parity.Grid (Fin n)} (h : Frame U (rows U)) :
    (#(net U l):ℝ) ≤ exp ((log (Freq l) - 10^4*l)*n) := by
  have hf := res_pos l
  refine (Nat.cast_le.mpr (net_bound h l)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have hh : (resolution l:ℝ)^(n-tested n) =
      exp (((n-tested n:ℕ):ℝ)*log (resolution l)) := by
    rw [exp_nat_mul,exp_log (Nat.cast_pos.mpr hf)]
  rw [hh]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) w.reports_le _)
    (exp_pos _).le).trans ?_
  have hs : tested n ≤ n := Nat.div_le_self _ _
  have ht : (n:ℝ) ≤ 2*10^8*tested n := by
    have hg : n < 10^8 * (tested n+1) := by unfold tested; omega
    have he : (n:ℝ) < 10^8 * (tested n+1:ℝ) := by exact_mod_cast hg
    linarith only [he,w.hn]
  rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub hs,log_resolution]
  have ha := mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (show 0 ≤ ((n:ℝ) - tested n)*l from mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs))
      (Nat.cast_nonneg _))
  linarith only [ha,mul_le_mul_of_nonneg_left (freq_lower l) (Nat.cast_nonneg (α := ℝ) (tested n)),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) l),
    show 0 ≤ (tested n:ℝ)*l by positivity]

end Scale

end Bernoulli.Cube
