module

public import Bernoulli.SparseMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large transform implies a short lift off a small exceptional set
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

open Cube ZMod

variable [NeZero q]

noncomputable def swing (S : Finset I) (x : I → ℝ) :=
  ∏ i ∈ S, (1 + turn (x i))/2

theorem swing_square (t : ℝ) :
    ‖(1 + turn t)/2‖^2 ≤ exp (-((t - round t)^2)/4) := by
  have he : ‖(1 + turn t)/2‖^2 = 1 - ‖1-turn t‖^2/4 := by
    have ht := turn_norm t
    have hz : (turn t).re * (turn t).re + (turn t).im * (turn t).im = 1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,ht,one_pow]
    rw [norm_div,Complex.norm_ofNat,div_pow,← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    linarith only [hz]
  have h := pow_le_pow_left₀ (abs_nonneg _) (turn_lo t) 2
  rw [sq_abs] at h
  rw [he]
  linarith only [h,add_one_le_exp (-((t - round t)^2)/4)]

def NearInts (x : I → ℝ) (t : ℝ) :=
  energy (x - realVec (round ∘ x)) ≤ t

theorem short_arc (J : Finset I) (x : I → ℝ) {t : ℝ}
    (hJ : (#J : ℝ) ≤ t) (h : exp (-t) ≤ ‖swing (Jᶜ) x‖) :
    NearInts x (10*t) := by
  classical
  let f := fun i => (x i - round (x i))^2
  have he : exp (-t)^2 ≤ exp ((-1/4) * ∑ i ∈ Jᶜ, f i) := by
    refine (pow_le_pow_left₀ (exp_pos _).le h 2).trans ?_
    rw [swing,norm_prod,← prod_pow,mul_sum,exp_sum]
    apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
    exact fun i _ => (swing_square _).trans_eq (by unfold f; congr 1; ring)
  rw [sq,← exp_add,exp_le_exp] at he
  have hj : ∑ i ∈ J, f i ≤ ∑ _i ∈ J, (1:ℝ) := by
    apply sum_le_sum
    intro i _
    unfold f
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2).trans (by norm_num)
  rw [sum_const,nsmul_eq_mul,mul_one] at hj
  change ∑ i, f i ≤ 10*t
  rw [← sum_add_sum_compl J f]
  linarith only [he,hJ,hj,Nat.cast_nonneg (α := ℝ) (#J)]

omit [Fintype I] [DecidableEq I] in
theorem swing_lift (S : Finset I) (x : I → ZMod q) :
    swing S (lift ∘ x) = fan S x := by simp [swing,fan,Cube.half,turn_lift]

end Bernoulli.Arc
