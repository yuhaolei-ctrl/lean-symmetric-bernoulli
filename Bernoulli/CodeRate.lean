module

public import Bernoulli.CaptureBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the coding cost and the rank tail
-/

@[expose] public section

namespace Bernoulli.Parity

variable {n t d b H m k K c : ℕ}

noncomputable def overhead (n b m k K : ℕ) : ℝ :=
  Real.log 2 + Real.log ((b:ℝ)+1) + m * (1 / ((k:ℝ)+1) + 2*K*Real.log ((n:ℝ)+1))

theorem cost_expand (hb : 0 < Real.log b) :
    encodingCost n t b H m k K (2 * d * Real.log b) =
      n * (overhead n b m k K + 40 * m * Real.log b / ((k:ℝ)+1) * d) +
        2 * t * Real.log (2*(H:ℝ)+1) * d := by
  unfold encodingCost columnBudget overhead ruleBudget columnRatio
  field_simp
  ring

theorem cost_small (hb : 0 < Real.log b)
    (ho : 100000000 * overhead n b m k K ≤ (d:ℝ))
    (hm : 4000000000 * (m:ℝ) * Real.log b ≤ (k:ℝ)+1)
    (ht : 200000000 * (t:ℝ) * Real.log (2*(H:ℝ)+1) ≤ n) :
    10000000 * encodingCost n t b H m k K (2 * d * Real.log b) ≤ (n:ℝ)*d := by
  have h1 : 100000000 * (40 * (m:ℝ) * Real.log b / ((k:ℝ)+1)) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hm])
  have h2 : 100000000 * (overhead n b m k K +
      40 * (m:ℝ) * Real.log b / ((k:ℝ)+1) * d) ≤ 2 * d := by
    linarith only [ho,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) d)]
  rw [cost_expand hb]
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) d)]

theorem rank_gain (hd : 3*d ≤ 2*n) (hc : 10000000 * (c+1) ≤ d) :
    n*d + 5000000 * (n*c) ≤ 5000000 * ((n-d)*(d/2/200000)) := by
  have ht : d ≤ 800000 * (d/2/200000) := by omega
  have h1 := Nat.mul_le_mul (show n ≤ 3*(n-d) by omega) ht
  have h2 := Nat.mul_le_mul_left n (show 10000000 * c ≤ d by omega)
  nlinarith only [h1,h2,Nat.zero_le (n*d)]

theorem absorb_cost {z : ℝ} (hd : 3*d ≤ 2*n) (hc : 10000000 * (c+1) ≤ d)
    (hz : 10000000 * z ≤ (n:ℝ)*d) :
    Real.exp z * (1/2:ℝ)^((n-d)*(d/2/200000)) ≤ (1/2:ℝ)^(n*c) := by
  let e := (n-d)*(d/2/200000)
  have hh : (n:ℝ)*d + 5000000 * (n*c:ℕ) ≤ 5000000 * (e:ℝ) := by
    exact_mod_cast rank_gain hd hc
  have hl : (1/2:ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    linarith only [this]
  have he : (0:ℝ) ≤ e - (n*c:ℕ) := by
    linarith only [hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) d)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_pow,
    one_div,Real.log_inv]
  change z + e * -Real.log 2 ≤ (n*c:ℕ) * -Real.log 2
  linarith only [mul_le_mul_of_nonneg_right hl he,hz,hh]

end Bernoulli.Parity
