module

public import Bernoulli.WordZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Losses for a block of digits

The loss in the number of words compared to full binary digits is
only linear in the rank. The step loss has the same bound.
-/

@[expose] public section

namespace Bernoulli.Parity

variable {n l u r m : ℕ}

theorem word_alphabet (u m : ℕ) :
    wordAlphabet (wordLength (5*u) m) ≤ m * Real.log 2 + 104 * u + 4 := by
  have ht : 2*(2*(wordLength (5*u) m + wordLength (5*u) m))+1 ≤ 2^(m+100*u+4) := by
    have he : wordLength (5*u) m = 2^(m+100*u) := by
      rw [wordLength,← pow_add,show 20*(5*u) = 100*u by omega]
    rw [he,pow_add _ _ 4]
    have := Nat.two_pow_pos (m+100*u)
    omega
  have hh := Real.log_le_log (show (0:ℝ) < 2*(((2*(wordLength (5*u) m +
    wordLength (5*u) m)):ℕ):ℝ)+1 by positivity) (show
    2*(((2*(wordLength (5*u) m+wordLength (5*u) m)):ℕ):ℝ)+1 ≤
    (2:ℝ)^(m+100*u+4) by exact_mod_cast ht)
  rw [Real.log_pow] at hh
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold wordAlphabet
  push_cast at hh ⊢
  linarith only [hh,hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) u),
    Nat.cast_nonneg (α := ℝ) u]

namespace Window

variable (w : Window n l u) (hr : (n:ℝ) ≤ r * ((2:ℝ)^u)^2)
include w hr

theorem word_count (hm : m ≤ l) :
    (m:ℝ) * r * Real.log 2 ≤ m * digitLog r (5*u) + 2*r := by
  have hs := w.height_extra hr
  have ht : 0 ≤ (1/2:ℝ)^(5*u) * (r * Real.log 2) + 2^(20*(5*u)) := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have hl := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm) ht).trans hs
  unfold digitLog
  linarith only [hl]

theorem word_spend : paritySpend n u ≤ r := by
  let R := (2:ℝ)^u
  have hd := w.digits_H (Bulk.cap_le n u)
  have hs := w.step_bound (Bulk.cap_le n u)
  have he : paritySpend n u * R^5 ≤ 19 * n * R := by
    unfold paritySpend R
    linarith only [mul_le_mul_of_nonneg_left hs
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (4*Bulk.cap n u)+1)),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]
  have h2 : (19:ℝ) ≤ R^2 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (by decide : 1 ≤ 2))
    rw [pow_one]
    linarith only [w.base]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < R^5 by unfold R; positivity)
  change (n:ℝ) ≤ r * R^2 at hr
  linarith only [he,mul_le_mul_of_nonneg_right hr (show 0 ≤ R by unfold R; positivity),
    mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ r * R^3 by unfold R; positivity)]

end Window

end Bernoulli.Parity
