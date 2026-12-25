module

public import Bernoulli.GiantPath
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faster than any power of the dimension

The simultaneous zero-coordinate bound still decays after multiplication
by an arbitrary fixed polynomial and by an exponential in n/log n with
a sufficiently small coefficient.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

theorem log_plus_tendsto : Tendsto (fun n : ℕ => Nat.log 2 (n+1)+1) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [eventually_ge_atTop (2^c)] with n hn
  exact (Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_succ n))).trans (Nat.le_succ _)

theorem giant_bits_dominate (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, b*(Nat.log 2 (n+1)+1) ≤ giantBits n := by
  let a := 8*b*localScale
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (a:ℝ)
  rw [mul_zero] at h
  filter_upwards [log_plus_tendsto.eventually (h.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))] with n he
  let t := Nat.log 2 (n+1)+1
  change (a:ℝ) * ((t:ℝ)^2 * (1/2:ℝ)^t) < 1 at he
  rw [← mul_assoc,one_div_pow,← div_eq_mul_one_div,div_lt_iff₀ (by positivity),one_mul] at he
  have ht : a*t^2 < 2^t := by exact_mod_cast he
  have hu : 2^t ≤ (n+1)*2 := by
    unfold t
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
  unfold giantBits localBits
  rw [Nat.le_div_iff_mul_le (by positivity),Nat.le_div_iff_mul_le localScale_pos]
  have he' : a*t^2 = b*t*(4*t)*localScale*2 := by unfold a; ring
  rw [he'] at ht
  change b*t*(4*t)*localScale ≤ n
  omega

noncomputable def giantCap (n : ℕ) : ℕ := 2^(giantBits n / 2)

theorem giant_cap_large (b : ℕ) : ∀ᶠ n : ℕ in atTop, (n+1)^b ≤ giantCap n := by
  filter_upwards [giant_bits_dominate (2*b)] with n hn
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  refine (Nat.pow_le_pow_left he.le _).trans ?_
  rw [← pow_mul,mul_comm _ b]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc] at hn
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ((mul_comm _ 2).le.trans hn)

theorem giant_cap_rate (b : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^b * (giantCap n:ℝ) * (1/2:ℝ)^giantBits n)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' := h.inv_tendsto_atTop
    change Tendsto (fun n : ℕ => ((↑(n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0) at h'
    simpa using h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [giant_cap_large (b+1)] with n hn
  change ((n:ℝ)+1)^b * (giantCap n:ℝ) * (1/2:ℝ)^giantBits n ≤ ((n:ℝ)+1)⁻¹
  rw [one_div_pow,← div_eq_mul_one_div,← one_div,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul,mul_right_comm,← pow_succ]
  have h : ((n:ℝ)+1)^(b+1) ≤ (giantCap n:ℝ) := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  rw [giantCap,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem giant_zero_decay (b : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^b * (giantCap n:ℝ) *
      prob (GiantZero (primeLimit n) (ι := Fin (n+1)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (giant_cap_rate (b+4)) (Eventually.of_forall fun n => mul_nonneg (by positivity) (prob_nonneg _)) ?_
  filter_upwards [giant_zero_eventual] with n hn
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end Bernoulli
