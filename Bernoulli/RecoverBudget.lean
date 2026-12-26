module

public import Bernoulli.CubeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of a list of possible large subspaces
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

namespace Scale

variable (w : Scale n l u)
include w

theorem target_upper : 10^7 * (target n:ℝ) ≤ n ∧ (n:ℝ) ≤ 2*10^7*(target n:ℝ) := by
  have hh : 10^7 ≤ n := by exact_mod_cast (by linarith only [w.hn] : (10^7:ℝ) ≤ n)
  unfold target
  constructor
  · exact_mod_cast Nat.mul_div_le n (10^7)
  · exact_mod_cast (show n ≤ 2*10^7*(n/10^7) by omega)

theorem overhead_small :
    10^8 * overhead n (secondPrice (u^8)) (priceDigits (u^8))
      (l/16) (ruleRadius l (u^8)) ≤ (seeds n u:ℝ) := by
  have h := w.code.overhead_bound
  have ht : (u:ℝ)^5 ≤ ((2:ℝ)^(u^8))^2 :=
    ((w.pow (a:=5) (by decide)).trans w.code.mid_real).trans (le_self_pow₀ w.code.one (by decide))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^(u^8))^2)
  linarith only [h,w.seeds_bounds.2,mul_le_mul_of_nonneg_right ht
    (Nat.cast_nonneg (α := ℝ) (seeds n u)),Nat.cast_nonneg (α := ℝ) n]

theorem codes_size :
    10000 * encodingCost n (seeds n u) (secondPrice (u^8)) 2
      (priceDigits (u^8)) (l/16) (ruleRadius l (u^8))
      (2 * target n * log (secondPrice (u^8))) ≤ (n:ℝ) * seeds n u := by
  have h := w.code
  have hp : 0 < log (secondPrice (u^8)) := by linarith only [h.second_log]
  have h1 : (10^6:ℝ)*(priceDigits (u^8):ℝ)*log (secondPrice (u^8)) *
      (u:ℝ)^5 ≤ (l/16:ℕ) + (1:ℝ) := by
    have hh := log_power_upper (10^26 * u^8)
    change log (secondPrice (u^8)) ≤ _ at hh
    push_cast at hh
    have he : (priceDigits (u^8):ℝ) = 2 * (10^26 * (u:ℝ)^8) := by
      unfold priceDigits
      push_cast
      norm_num
    rw [he]
    have hl : (l:ℝ) ≤ 16 * (((l/16:ℕ):ℝ)+1) := by
      exact_mod_cast (show l ≤ 16*(l/16+1) by omega)
    have ht := mul_le_mul_of_nonneg_right w.hu (by positivity : 0 ≤ (u:ℝ)^21)
    linarith only [hl,w.pow (a := 22) (by decide),ht,
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (u:ℝ)^13),
      show (0:ℝ) ≤ (u:ℝ)^21 by positivity]
  have h2 : (n:ℝ) * (40 * priceDigits (u^8) * log (secondPrice (u^8)) /
      (((l/16:ℕ):ℝ)+1)) ≤ seeds n u := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (seeds n u))
    have hh := mul_le_mul_of_nonneg_right w.seeds_bounds.2 (by positivity :
      0 ≤ (priceDigits (u^8):ℝ) * log (secondPrice (u^8)))
    linarith only [he,hh,show (0:ℝ) ≤ n * (priceDigits (u^8):ℝ) *
      log (secondPrice (u^8)) by positivity]
  rw [cost_expand hp]
  have h3 : Real.log (2*((2:ℕ):ℝ)+1) ≤ 4 := by
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have ht := mul_le_mul_of_nonneg_right w.target_upper.1 (Nat.cast_nonneg (α := ℝ) (seeds n u))
  have h4 := mul_le_mul_of_nonneg_left w.overhead_small (Nat.cast_nonneg (α := ℝ) n)
  have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (target n))
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (seeds n u:ℝ)*target n)
  ring_nf at h4 h5 h6 ht ⊢
  linarith only [ht,h4,h5,h6,show (0:ℝ) ≤ n * (seeds n u:ℝ) by positivity]

end Scale

end Bernoulli.Cube
