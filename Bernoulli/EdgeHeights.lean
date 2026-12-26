module

public import Bernoulli.EdgeRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the large-order cutoff across successive minor sizes
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

namespace Range

variable (w : Range n l u)
include w

theorem below (hm : m ≤ n) : digits m ≤ l := by
  by_contra! h
  have he : l ≤ Nat.log 2 m := Nat.le_of_lt_succ h
  have hp : 0 < m := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,Nat.log_zero_right] at he
    have hx : (l:ℝ) ≤ 0 := by exact_mod_cast he
    linarith only [hx,Size.positive w.window]
  exact w.window.hi.not_ge ((Nat.pow_le_pow_right (by decide) he).trans
    ((Nat.pow_log_le_self _ hp.ne').trans hm))

theorem cutoff (hm : m ≤ n) (hs : n ≤ 2*m) :
    10^6 * Cube.height m (digits m) (digits (digits m)) ≤ l * length n boost := by
  have hp := boost_pos
  have hu := (w.scales m hm hs).1.up
  have hv : 10^6 * (boost:ℝ)^16 ≤ digits (digits m) := by
    have he : 10^10*((high:ℝ)+1)*boost ≤ digits (digits m) := by
      exact_mod_cast (w.scales m hm hs).2
    have hh : (boost:ℝ)^16 ≤ high := by
      exact_mod_cast (show boost^16 ≤ high from Nat.le_add_right _ _)
    linarith only [hh,he,Nat.cast_nonneg (α := ℝ) high,Nat.cast_nonneg (α := ℝ) boost,
      mul_le_mul_of_nonneg_left boost_big (Nat.cast_nonneg (α := ℝ) high)]
  rw [Cube.height,length,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  have he := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hm) (Nat.cast_le.mpr (w.below hm))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (boost:ℝ)^16 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ (n:ℝ)*l by positivity)]

theorem toll (ht : boost ≤ t) : (boost:ℝ) ≤ tariff u t := by
  rw [tariff,le_min_iff]
  exact ⟨by exact_mod_cast ht,by linarith only [Nat.cast_le (α := ℝ) |>.mpr w.boost_le,
                     Nat.cast_nonneg (α := ℝ) u]⟩

theorem many_tests {d : ℕ} (hd : 0 < d) (hd' : d ≤ n.factorial) (he : log d ≤ (n:ℝ)*l) :
    (#(tests d ((l:ℝ)*length n boost)):ℝ) ≤ exp (0.001*n) := by
  have hh := w.band.count (Nat.cast_nonneg _) le_rfl hd hd' he
  refine hh.trans (exp_le_exp.mpr ?_)
  have h1 : (10^10:ℝ)*tariff u boost * length n boost ≤ n := by
    have ht : 10^10*tariff u boost ≤ (boost:ℝ)^16 := by
      have hs := pow_le_pow_right₀ w.band.one (show 2 ≤ (16:ℕ) by decide)
      unfold tariff
      linarith only [hs,mul_le_mul_of_nonneg_right boost_big (Nat.cast_nonneg (α := ℝ) boost),
        min_le_left (boost:ℝ) (10*(u:ℝ)),boost_big]
    exact (mul_le_mul_of_nonneg_right ht (length_nonneg _ _)).trans_eq (product_length boost_pos _)
  have h2 : (10^10:ℝ)*exp (-(10*(u:ℝ))) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [add_one_le_exp (10*(u:ℝ)),boost_big,Nat.cast_le (α := ℝ) |>.mpr w.boost_le]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

end Range

end Edge

end Bernoulli.Profile
