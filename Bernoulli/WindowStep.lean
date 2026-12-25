module

public import Bernoulli.WindowEligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss at a parity step and in the subsequent lattice selection
-/

@[expose] public section

namespace Bernoulli.Parity.Window

variable {n l u H : ℕ} (w : Window n l u)
include w

theorem budget_bound : budget n (n*(2*1)) ≤ 10 * n * ((2:ℝ)^u) := by
  have he : (2*(↑(n*(2*1)):ℝ)+1) * (2*n+1) ≤ 8 * ((n:ℝ)+1)^2 := by
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity),Real.log_pow] at hh
  have hi := w.log_upper.trans w.mid_real
  have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  push_cast at hh
  have ht : Real.log ((2*(↑(n*(2*1)):ℝ)+1) * (2*n+1)) ≤ 10 * (2:ℝ)^u := by
    push_cast
    linarith only [hh,hi,h8,w.one]
  rw [budget,mul_comm (10:ℝ) n,mul_assoc (n:ℝ) 10]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem digits_H (hH : (H:ℝ) * ((2:ℝ)^u)^110 ≤ n) :
    ((Nat.log 2 (4*H)+1:ℕ):ℝ) ≤ (2:ℝ)^u := by
  have hu : (4:ℝ) ≤ ((2:ℝ)^u)^110 := by
    exact le_trans (by rw [pow_one]; linarith only [w.base])
      (pow_le_pow_right₀ w.one (show 1 ≤ 110 by decide))
  have hh : 4*H ≤ n := by
    have ht : 4*(H:ℝ) ≤ n := by
      linarith only [hH,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) H)]
    exact_mod_cast ht
  refine le_trans (Nat.cast_le.mpr ?_) w.mid_real
  by_cases h : 4*H = 0
  · rw [h,Nat.log_zero_right]
    have := w.linear
    have := w.small
    omega
  exact Nat.log_lt_of_lt_pow h (hh.trans_lt w.hi)

theorem step_bound (hH : (H:ℝ) * ((2:ℝ)^u)^110 ≤ n) :
    stepCost n (4*H) (5*u) * ((2:ℝ)^u)^5 ≤ 19 * n := by
  let R := (2:ℝ)^u
  have h1 : R^105 ≤ n :=
    (pow_le_pow_right₀ w.one (by decide : 105 ≤ 200)).trans w.real_large
  have h2 : (H:ℝ) * R^106 ≤ n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.one (by decide : 106 ≤ 110))
      (Nat.cast_nonneg _)).trans hH
  have h3 : Real.log ((n:ℝ)+1) ≤ R := w.log_upper.trans w.mid_real
  have he : (1/2:ℝ)^(5*u) * R^5 = 1 := by
    rw [one_div_pow,show R^5 = (2:ℝ)^(5*u) by unfold R; rw [← pow_mul,mul_comm u]]
    exact one_div_mul_cancel (by positivity)
  have hf : (2:ℝ)^(20*(5*u)) = R^100 := by
    unfold R
    rw [← pow_mul,show 20*(5*u) = u*100 by omega]
  unfold stepCost liftCost
  push_cast
  rw [hf]
  change (2 * ((1/2:ℝ)^(5*u) * n) + (R^100 + 2 * (R^100 * (2 * (4*H))) *
    Real.log ((n:ℝ)+1))) * R^5 ≤ 19 * n
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ H * R^105 by unfold R; positivity)
  linarith only [h1,h2,h4,congrArg (fun x => x * (n:ℝ)) he]

end Bernoulli.Parity.Window
