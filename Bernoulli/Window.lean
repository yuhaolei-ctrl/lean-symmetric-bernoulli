module

public import Bernoulli.IsotropicTail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two logarithmic scales

The parameter l is the binary length of n. The smaller parameter u
can be any fixed positive multiple of the binary length of l for
all sufficiently large n.
-/

@[expose] public section

namespace Bernoulli.Parity

open Filter Topology

def digits (n : ℕ) := Nat.log 2 n + 1

theorem digits_pos (n : ℕ) : 0 < digits n := Nat.succ_pos _

theorem digits_lower {n : ℕ} (hn : 0 < n) : 2^digits n ≤ 2*n := by
  rw [digits,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.pow_log_le_self _ hn.ne'

theorem digits_upper (n : ℕ) : n < 2^digits n :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem digits_tendsto : Tendsto digits atTop atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [eventually_ge_atTop (2^c)] with n hn
  exact (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.le_succ _)

theorem digits_poly (a d : ℕ) : ∀ᶠ n : ℕ in atTop, a * (digits n)^d ≤ n := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul ((2*a:ℕ):ℝ)
  rw [mul_zero] at h
  filter_upwards [digits_tendsto.eventually (h.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))),eventually_gt_atTop 0] with n he hn
  change ((2*a:ℕ):ℝ) * ((digits n:ℝ)^d * (1/2:ℝ)^digits n) < 1 at he
  rw [← mul_assoc,one_div_pow,← div_eq_mul_one_div,div_lt_iff₀ (by positivity),one_mul] at he
  have ht : 2*a*digits n^d < 2^digits n := by exact_mod_cast he
  have hs := ht.trans_le (digits_lower hn)
  rw [mul_assoc] at hs
  omega

structure Window (n l u : ℕ) : Prop where
  lo : 2^l ≤ 2*n
  hi : n < 2^l
  small : 100 ≤ u
  mid : l ≤ 2^u
  gap : 10000000000000000000000000000000000000000000000000000000000000000000000 * u^2 ≤ l

theorem window_eventual {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, Window n (digits n) (D * digits (digits n)) := by
  filter_upwards [eventually_gt_atTop 0,(digits_tendsto.comp digits_tendsto).eventually
    (eventually_ge_atTop 100),digits_tendsto.eventually
      (digits_poly (10000000000000000000000000000000000000000000000000000000000000000000000 * D^2) 2)] with n hn ht hg
  have he := Nat.le_mul_of_pos_left (digits (digits n)) hD
  refine ⟨digits_lower hn,digits_upper _,le_trans ht he,
    (digits_upper _).le.trans (Nat.pow_le_pow_right (by decide) he),?_⟩
  rwa [mul_pow,← mul_assoc]

namespace Window

variable {n l u : ℕ} (w : Window n l u)
include w

theorem linear : 10000000000000000000000000000000000000000000000000000000000000000000000 * u ≤ l := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) w.gap
  have := w.small
  nlinarith

theorem large : 2^(200*u) ≤ n := by
  have ht := w.linear
  have hu := w.small
  have hs := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 200*u+1 ≤ l by omega)
  rw [pow_succ] at hs
  have := w.lo
  omega

theorem real_large : ((2:ℝ)^u)^200 ≤ n := by
  rw [← pow_mul,mul_comm u]
  exact_mod_cast w.large

theorem mid_real : (l:ℝ) ≤ (2:ℝ)^u := by exact_mod_cast w.mid

theorem log_upper : Real.log ((n:ℝ)+1) ≤ l := by
  have he : (n:ℝ)+1 ≤ (2:ℝ)^l := by exact_mod_cast w.hi
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hh
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) l)]

end Window

end Bernoulli.Parity
