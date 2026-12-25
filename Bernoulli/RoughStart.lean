module

public import Bernoulli.SmoothCount
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The smallest prime outside the dictionary grows faster than linearly
-/

@[expose] public section

namespace Bernoulli

open Filter

theorem count_prime_log_two :
    ∀ᶠ n : ℕ in atTop, Nat.primeCounting n * Nat.log 2 n ≤ 8*n := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0:ℝ) < 1)),eventually_ge_atTop 2] with n hh hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [Nat.floor_natCast,le_div_iff₀ (Real.log_pos hp)] at hh
  have h1 := Real.log_le_log (by positivity :
    (0:ℝ) < (2:ℝ)^Nat.log 2 n) (show (2:ℝ)^Nat.log 2 n ≤ (n:ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  rw [Real.log_pow] at h1
  have ht : (Nat.log 2 n:ℝ) * (1/2) ≤ Real.log n := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have he : (1/2:ℝ) ≤ Real.log 2 := by norm_num at h2; linarith
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans h1
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting n))
  have hv := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<4)) (Nat.cast_nonneg (α := ℝ) n)
  have hf : (Nat.primeCounting n:ℝ) * Nat.log 2 n ≤ 8*n := by linarith only [hh,hu,hv]
  exact_mod_cast hf

theorem square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem depth_small (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * dictDepth n ≤ Nat.log 2 n := by
  filter_upwards [eventually_ge_atTop (2^(2^(2*c+42) : ℕ))] with n hn
  let u := Nat.log 2 (Nat.log 2 n + 1)
  have hu : 2*c+42 ≤ u := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _))
  have h := (square_le_two_pow u (by omega)).trans
    (Nat.pow_log_le_self 2 (by omega : Nat.log 2 n+1 ≠ 0))
  have hc : c*(42+u) < u*u := by nlinarith
  unfold dictDepth
  exact Nat.le_of_lt_succ (hc.trans_le h)

theorem roughStart_large (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*n < roughStart n := by
  by_cases hc : C = 0
  · filter_upwards with n
    rw [hc,zero_mul]
    exact (Nat.prime_nth_prime _).pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp count_prime_log_two
  filter_upwards [depth_small (8*C*1099511627776),eventually_ge_atTop N] with n h hn
  have hcn : n ≤ C*n := Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hN _ (hn.trans hcn)
  have h2 := Nat.log_monotone (b := 2) hcn
  have hp := Nat.mul_le_mul_left (Nat.primeCounting (C*n)) (h.trans h2)
  have hd : 0 < dictDepth n := by unfold dictDepth; omega
  refine (Nat.gc_count_nth Nat.infinite_setOfPred_prime _ _).mp ?_
  change Nat.primeCounting (C*n) ≤ dictBits n / dictDepth n
  rw [Nat.le_div_iff_mul_le hd,dictBits,Nat.le_div_iff_mul_le (by decide)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*C by positivity)
  refine le_trans ?_ ((hp.trans h1).trans_eq (by ring))
  exact le_of_eq (by ring)

end Bernoulli
