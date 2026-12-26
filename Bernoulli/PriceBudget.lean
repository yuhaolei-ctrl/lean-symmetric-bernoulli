module

public import Bernoulli.PriceBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking all hypotheses in the uniform inverse atom bound
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}

namespace Band

variable (h : Band n l u t)
include h

theorem depth_room : 1000 * price n u t ≤ depth t * slack n t := by
  have h1 := mul_le_mul_of_nonneg_left h.t3.le (Nat.cast_nonneg (α := ℝ) t)
  have h2 := mul_le_mul_of_nonneg_left h.t3.ge (Nat.cast_nonneg (α := ℝ) t)
  have hh := price_bound n u t
  rw [depth,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [h1,h2,hh,h.price_pos]

theorem width : 256 * depth t * price n u t ≤ (n:ℝ)/2 := by
  have hp : (10^70:ℝ) ≤ (t:ℝ)^11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.big _)
  have hu := mul_le_mul_of_nonneg_right hp (by
    exact mul_nonneg (by positivity : 0 ≤ (t:ℝ)^5) (length_nonneg n t))
  have hh := mul_le_mul_of_nonneg_left (price_bound n u t) (by positivity : 0 ≤ (t:ℝ)^4)
  simp only [depth,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hu,hh,product_length h.pos n,Nat.cast_nonneg (α := ℝ) n]

theorem overhead : 4096 * depth t * price n u t * price n u t ≤
    (n:ℝ)/2 * slack n t := by
  have hp : (10^104:ℝ) ≤ (t:ℝ)^7 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.big _)
  have hl : 0 ≤ length n t := length_nonneg _ _
  have hu := mul_le_mul_of_nonneg_right hp (by positivity :
    0 ≤ (t:ℝ)^6 * (length n t)^2)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.price_pos
    (price_bound n u t) 2) (by positivity : 0 ≤ (t:ℝ)^4)
  have he : (n:ℝ)*slack n t = (t:ℝ)^13 * (length n t)^2 := by
    calc
      _ = ((t:ℝ)^16 * length n t) * slack n t := by rw [product_length h.pos]
      _ = (t:ℝ)^13 * length n t * ((t:ℝ)^3 * slack n t) := by ring
      _ = _ := by rw [h.t3]; ring
  simp only [depth,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hu,hh,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (by linarith only [h.slack_big] : 0 ≤ slack n t)]

theorem budget (hm : m ≤ n) (hm' : n ≤ 2*m) :
    Spectrum.Budget m (depth t) 1 (price n u t) (slack n t) := by
  have ht : (n:ℝ) ≤ 2*m := by exact_mod_cast hm'
  have hg : 0 ≤ slack n t := by linarith only [h.slack_big]
  refine ⟨depth_pos h.lo,h.slack_big,h.depth_room,by linarith only [h.width,ht],?_,?_⟩
  · exact h.overhead.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hg)
  · rw [Nat.cast_one,one_mul]
    linarith only [Size.log_small h.window hm,h.room,Size.positive h.window]

omit h in
theorem exp_poly (t : ℕ) : 10^20 * (t:ℝ)^16 ≤ exp (1000*t) := by
  have hh : 25*(t:ℝ) ≤ exp (25*t) := by linarith only [add_one_le_exp (25*(t:ℝ))]
  calc
    _ ≤ (25*t:ℝ)^16 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ exp (25*t)^16 := pow_le_pow_left₀ (by positivity) hh _
    _ ≤ _ := by
      rw [← exp_nat_mul,exp_le_exp]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem loss (hm : m ≤ n) :
    10^20 * m * exp (-(1000*(t:ℝ))) ≤ length n t := by
  have ht := h.pos
  rw [exp_neg,← div_eq_mul_inv,length,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have hh := mul_le_mul (Nat.cast_le.mpr hm : (m:ℝ) ≤ n) (exp_poly t)
    (by positivity) (by positivity)
  linarith only [hh]

theorem threshold (hm : m ≤ n) :
    10^8 * Spectrum.threshold m l (1000*t) (slack n t) (price n u t) ≤
      l * length n t := by
  have hg := h.slack_small
  have hl := Size.positive h.window
  have ht : 0 ≤ (l:ℝ) := by positivity
  have hx := length_nonneg n t
  unfold Spectrum.threshold
  linarith only [h.price_l,mul_le_mul_of_nonneg_left h.t_slack ht,hg,
    mul_le_mul_of_nonneg_left (h.loss hm) ht, mul_le_mul_of_nonneg_right hl hx,hx]

end Band

end Bernoulli.Profile
