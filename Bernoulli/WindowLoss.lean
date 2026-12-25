module

public import Bernoulli.WindowStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preserving rank through the selections
-/

@[expose] public section

namespace Bernoulli.Parity.Window

variable {n l u H r : ℕ} (w : Window n l u)
include w

theorem loss (hH : (H:ℝ) * ((2:ℝ)^u)^110 ≤ n) :
    2 * selectionLoss n 1 H (5*u) (5*u) * ((2:ℝ)^u) ≤ n := by
  let R := (2:ℝ)^u
  have he : (1/2:ℝ)^(5*u) * R^5 = 1 := by
    rw [one_div_pow,show R^5 = (2:ℝ)^(5*u) by unfold R; rw [← pow_mul,mul_comm u]]
    exact one_div_mul_cancel (by positivity)
  have hh := mul_le_mul_of_nonneg_left (w.step_bound hH)
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (4*H)+1))
  have ht := mul_le_mul_of_nonneg_right (w.digits_H hH) (Nat.cast_nonneg (α := ℝ) n)
  have hc := congrArg (fun x => x * budget n (n*(2*1))) he
  have hl : selectionLoss n 1 H (5*u) (5*u) * R^5 ≤ 29 * n * R := by
    unfold selectionLoss R
    unfold R at hc
    linarith only [hh,ht,hc,w.budget_bound]
  have h5 : (58:ℝ) ≤ R^3 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (by decide : 1 ≤ 3))
    rw [pow_one]
    linarith only [w.base]
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ n * R by unfold R; positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < R^4 by unfold R; positivity)
  change 2 * selectionLoss n 1 H (5*u) (5*u) * R * R^4 ≤ n * R^4
  linarith only [hl,h6]

theorem loss_lt {z : ℝ} (hH : (H:ℝ) * ((2:ℝ)^u)^110 ≤ n) (hz : (n:ℝ) ≤ z * 2^u) :
    selectionLoss n 1 H (5*u) (5*u) < z := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) w.large
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2^u by positivity)
  linarith only [w.loss hH,hz,Nat.cast_pos (α := ℝ) |>.mpr hn]

theorem retained {z : ℝ} (hH : (H:ℝ) * ((2:ℝ)^u)^110 ≤ n) (hz : (n:ℝ) ≤ z * 2^u)
    (hr : z ≤ r * Real.log (2*((1:ℕ):ℝ)+1) + selectionLoss n 1 H (5*u) (5*u)) :
    (n:ℝ) ≤ r * ((2:ℝ)^u)^2 := by
  have h1 : Real.log (2*((1:ℕ):ℝ)+1) ≤ 2 := by
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h2 : z ≤ 2 * r + selectionLoss n 1 H (5*u) (5*u) := by
    linarith only [hr,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)]
  have h3 : (4:ℝ) ≤ 2^u := by linarith only [w.base]
  have h4 := mul_le_mul_of_nonneg_right h3
    (by positivity : (0:ℝ) ≤ r * (2:ℝ)^u)
  linarith only [h4,w.loss hH,hz,mul_le_mul_of_nonneg_right h2
    (show (0:ℝ) ≤ 2^u by positivity)]

end Bernoulli.Parity.Window
