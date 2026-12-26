module

public import Bernoulli.SlotCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted choice avoiding many shifted tests
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem mean_finset (s : Finset I) (F : I → Ω → ℝ) :
    mean (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, mean (F i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem simultaneous {W : Ω → ℝ} (hW : ∀ x, 0 ≤ W x) (hZ : 0 < mean W)
    {g : ℝ} (hg : 10 ≤ g) (T : Finset I) (ht : (#T:ℝ) ≤ exp g)
    (f : I → Ω → ℝ) (he : ∀ i ∈ T,
      mean (fun x => W x * (f i x)^2) ≤ mean W / exp (5*g)) :
    ∃ x, mean W/2 ≤ W x ∧ ∀ i ∈ T, f i x ≤ exp (-g) := by
  by_contra hh
  let F := fun i x => W x * (f i x)^2
  have h0 (i : I) (x : Ω) : 0 ≤ F i x := mul_nonneg (hW _) (sq_nonneg _)
  have hm : mean W ≤ mean (fun x => mean W/2 + exp (2*g) * ∑ i ∈ T, F i x) := by
    apply mean_mono
    intro x
    by_cases hx : mean W/2 ≤ W x
    · have hf : ¬ ∀ i ∈ T, f i x ≤ exp (-g) := fun h => hh ⟨x,hx,h⟩
      push Not at hf
      obtain ⟨i,hi,hl⟩ := hf
      have hs : 1 ≤ exp (2*g) * (f i x)^2 := by
        rw [two_mul,exp_add,← sq,← mul_pow]
        apply one_le_pow₀
        rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)] at hl
        rw [mul_comm]
        exact hl.le
      have hu := mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => F j x)
        (fun j _ => h0 j x) hi) (exp_pos (2*g)).le
      unfold F at *
      linarith only [hu,mul_le_mul_of_nonneg_left hs (hW x),hZ]
    exact (not_le.mp hx).le.trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
      (sum_nonneg fun i _ => h0 i x)))
  rw [mean_add,mean_const,mean_const_mul,mean_finset T F] at hm
  have ha : (∑ i ∈ T, mean (F i)) ≤ exp g * (mean W / exp (5*g)) := by
    refine (sum_le_sum he).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hb : exp (2*g)*(exp g*(mean W/exp (5*g))) ≤ mean W / 4 := by
    have hc : 4 * exp (2*g)*exp g ≤ exp (5*g) := by
      rw [show 5*g=2*g+2*g+g by ring, exp_add,exp_add]
      have hi : 4 ≤ exp (2*g) := by linarith only [hg,add_one_le_exp (2*g)]
      gcongr
    field_simp
    rw [mul_comm g 5]
    linarith only [hc]
  linarith only [hm,hb,mul_le_mul_of_nonneg_left ha (exp_pos (2*g)).le,hZ]

end Bernoulli.Cube
