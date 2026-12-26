module

public import Bernoulli.AssembleScreen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer lifts of short arcs and rounding errors
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open ZMod

variable {q : ℕ} [NeZero q]

noncomputable def turn (t : ℝ) := Complex.exp (Complex.I * (↑(2*π*t):ℂ))

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn,turn,turn,mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem turn_int (a : ℤ) : turn a = 1 := by
  unfold turn
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  ring

theorem turn_norm (t : ℝ) : ‖turn t‖ = 1 := by simp [turn,Complex.norm_exp]

theorem turn_dist (s t : ℝ) : ‖turn s - turn t‖ = ‖turn (s-t)-1‖ := by
  rw [show turn s = turn (s-t) * turn t by rw [← turn_add,sub_add_cancel]]
  rw [← sub_one_mul,norm_mul,turn_norm,mul_one]

theorem turn_le (x : ℝ) : ‖turn x-1‖ ≤ 8*|x| := by
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*π*x)).trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0<2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith only [pi_lt_four]) (abs_nonneg _)

theorem turn_lo (x : ℝ) : |x-round x| ≤ ‖1-turn x‖ := by
  let t : ℝ := x-round x
  have ht : |π*t| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le,
      show |t| = |x-(round x:ℝ)| from rfl]
  have he : 2*|t| ≤ |sin (π*t)| := by
    have hs := mul_abs_le_abs_sin ht
    rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hs
    exact hs
  have hu : turn x = turn t := by
    conv_lhs => rw [← sub_add_cancel x (round x:ℝ),turn_add,turn_int,mul_one]
  rw [hu,norm_sub_rev,turn,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*t/2=π*t by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |t| ≤ _
  linarith only [he,abs_nonneg t]

noncomputable def lift (x : ZMod q) : ℝ := (x.val:ℝ)/q

theorem lift_bounds (x : ZMod q) : 0 ≤ lift x ∧ lift x < 1 := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [lift]
  exact ⟨by positivity,(div_lt_one hq).mpr (Nat.cast_lt.mpr x.val_lt)⟩

theorem turn_lift (x : ZMod q) : turn (lift x) = stdAddChar x := by
  rw [stdAddChar_apply,toCircle_apply,turn,lift]
  push_cast
  congr 1
  ring

end Bernoulli.Cube
