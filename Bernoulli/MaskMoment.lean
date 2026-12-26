module

public import Bernoulli.ApartSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thinning separated families on the same set of coordinates
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

open Spectrum

variable {d : ℕ} [NeZero d]

theorem mask_moment (S : Finset (Fin n)) :
    mean (fun p : Fin n → Fin d => exp (-((#(S ∩ chosen p)):ℝ))) ≤ exp (-(#S:ℝ)/(2*d)) := by
  let f := fun i (p : Fin d) => if i ∈ S then (if p = 0 then exp (-1) else 1) else 1
  have he (p : Fin n → Fin d) :
      exp (-((#(S ∩ chosen p)):ℝ)) = ∏ i, f i (p i) := by
    unfold f
    rw [← prod_filter,← prod_filter]
    have hs : (univ.filter fun i => i ∈ S).filter (fun i => p i = 0) = S ∩ chosen p := by
      ext i
      simp [chosen]
    rw [hs,prod_const,← Real.exp_nat_mul]
    ring_nf
  simp_rw [he]
  rw [mean_pi_mul f]
  have hh : (∏ i, mean (f i)) = ∏ _i ∈ S, (1 - 1/(d:ℝ)*(1-exp (-1))) := by
    rw [← prod_subset (subset_univ S)]
    · apply prod_congr rfl
      intro i hi
      simpa only [f,ite_eq_left hi] using (marked_mean (d := d) (exp (-1)))
    · intro i _ hi
      simp [f,hi,mean_const]
  rw [hh,prod_const]
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hdp : (0:ℝ) < d := by linarith
  have ha : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
    linarith only [Real.add_one_le_exp 1]
  rw [show -(#S:ℝ)/(2*d) = #S*(-1/(2*(d:ℝ))) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ hdp]
    linarith only [hd,exp_pos (-1)]
  · refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    linarith only [ha]

def thinning := 10^12

instance : NeZero thinning := ⟨by unfold thinning; norm_num⟩

theorem mask_loss (w : Scale n l u) (S : Finset (Fin n)) (h : (n:ℝ) ≤ (#S:ℝ)*u^2) :
    prob (fun p : Fin n → Fin thinning => (#(S ∩ chosen p):ℝ)*u^3 < n)
      ≤ exp (-(n:ℝ)/(10^13*u^2)) := by
  have hu : (0:ℝ) < u := Nat.cast_pos.mpr w.up
  let a := exp (-(n:ℝ)/(u:ℝ)^3)
  apply le_of_mul_le_mul_left _ (show 0 < a from exp_pos _)
  refine (prob_markov _ _ (fun _ => exp_pos _ |>.le) a ?_).trans
    ((mask_moment (d := thinning) S).trans ?_)
  · intro p hp
    apply exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity : (0:ℝ)<(u:ℝ)^3)]
    linarith only [hp]
  unfold a thinning
  rw [← exp_add,exp_le_exp]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hu.le,
    mul_le_mul_of_nonneg_right w.hu (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]

end Bernoulli.Cube
