module

public import Bernoulli.PriceConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound for a finite sum of inverse three-halves powers
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Real

variable {p M t : ℕ}

noncomputable def kernelWeight (t : ℕ) := √(t:ℝ) / (t:ℝ)^2

theorem kw_pos (t : ℕ) : 0 ≤ kernelWeight t := by unfold kernelWeight; positivity

theorem kw_step (ht : 1 ≤ t) : kernelWeight t ≤ 4/√(t:ℝ) - 4/√((t:ℝ)+1) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have ha : (√(t:ℝ))^2 = t := Real.sq_sqrt ht0.le
  have hb := Real.sq_sqrt (show 0 ≤ (t:ℝ)+1 by positivity)
  have hs : √(t:ℝ) ≤ √((t:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have he : (√((t:ℝ)+1) - √(t:ℝ)) * (√((t:ℝ)+1) + √(t:ℝ)) = 1 := by
    nlinarith only [ha,hb]
  have hc : √((t:ℝ)+1) * (√((t:ℝ)+1) + √(t:ℝ)) ≤ 4*t := by
    nlinarith only [hb,ht',mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg ((t:ℝ)+1))]
  have hd : √((t:ℝ)+1) ≤ 4*t*(√((t:ℝ)+1)-√(t:ℝ)) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √((t:ℝ)+1)+√(t:ℝ))
    rw [mul_assoc (4*t:ℝ),he,mul_one]
    exact hc
  unfold kernelWeight
  field_simp
  nlinarith only [congrArg (· * √((t:ℝ)+1)) ha,mul_le_mul_of_nonneg_left hd ht0.le]

theorem kw_sum (M : ℕ) : ∑ t ∈ Icc 1 M, kernelWeight t ≤ 4 := by
  suffices ∑ t ∈ Icc 1 M, kernelWeight t ≤ 4 - 4/√((M:ℝ)+1) from
    this.trans (sub_le_self _ (by positivity))
  induction M with
  | zero => simp
  | succ M ih =>
    have hs : Icc 1 (M+1) = insert (M+1) (Icc 1 M) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [hs,sum_insert (by simp)]
    have hk := kw_step (Nat.succ_pos M)
    rw [Nat.cast_succ] at hk ⊢
    linarith only [ih,hk]

end Bernoulli.Frame
