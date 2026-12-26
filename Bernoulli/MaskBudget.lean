module

public import Bernoulli.MaskMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform budget for signed integer frequencies
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

def tones (l : ℕ) : Finset ℤ := Icc (-(Freq l:ℤ)) (Freq l:ℤ)

@[simp] theorem mem_tones {p : ℤ} : p ∈ tones l ↔ |p| ≤ (Freq l:ℤ) := by
  rw [tones,mem_Icc,abs_le]

theorem tone_count (l : ℕ) : #(tones l) ≤ 3 * Freq l := by
  rw [tones,Int.card_Icc]
  have h := freq_pos l
  omega

namespace Scale

variable (w : Scale n l u)
include w

theorem tones_le : (#(tones l):ℝ) ≤ exp (2*10^13*l) := by
  refine (Nat.cast_le.mpr (tone_count l)).trans ?_
  have hf := freq_pos l
  rw [Nat.cast_mul,Nat.cast_ofNat,← log_le_iff_le_exp (by positivity),log_mul (by norm_num)
    (by positivity)]
  linarith only [freq_log l,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),w.hl]

theorem mask_budget : (#(tones l):ℝ)*exp (-(n:ℝ)/(10^13*u^2)) ≤ 1/4 := by
  refine (mul_le_mul_of_nonneg_right w.tones_le (exp_pos _).le).trans ?_
  have hp := w.up
  have ht : 2*10^13*(l:ℝ) + 4 ≤ (n:ℝ)/(10^13*u^2) := by
    rw [le_div_iff₀ (by positivity)]
    have ht := mul_le_mul_of_nonneg_left (w.pow (a := 2) (by decide))
      (show 0 ≤ (2*10^13*(l:ℝ)+4)*10^13 by positivity)
    have hi := mul_le_mul_of_nonneg_right w.hl (Nat.cast_nonneg (α := ℝ) l)
    have hj := mul_le_mul_of_nonneg_right w.hl (show 0 ≤ (l:ℝ)^2 by positivity)
    linarith only [hi,hj,ht,w.high (k := 3) (by decide),w.hl]
  rw [← exp_add,neg_div]
  refine (exp_le_exp.mpr (show _ ≤ (-4:ℝ) by linarith only [ht])).trans ?_
  rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<4)]
  linarith only [Real.add_one_le_exp 4]

theorem small_mask :
    prob (fun p : Fin n → Fin thinning => (n:ℝ) < 10^10 * (#(Spectrum.chosen p):ℝ)) ≤ 1/4 := by
  have he := prob_markov (fun p : Fin n → Fin thinning =>
    (n:ℝ) < 10^10 * (#(Spectrum.chosen p):ℝ)) (fun p => (#(Spectrum.chosen p):ℝ))
    (fun _ => by positivity) ((n:ℝ)/10^10) (fun p hp => by linarith only [hp])
  rw [Spectrum.chosen_size,Fintype.card_fin] at he
  norm_num [thinning] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n from Nat.cast_pos.mpr w.np)
  norm_num [thinning]
  linarith only [he,w.hn]

end Scale

end Bernoulli.Cube
