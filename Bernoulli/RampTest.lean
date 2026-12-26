module

public import Bernoulli.FlipVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A clipped linear function testing a short interval
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}

noncomputable def ramp (b t : ℝ) := min b (max (-b) t)

theorem ramp_mono (b : ℝ) : Monotone (ramp b) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem ramp_abs (hb : 0 ≤ b) (t : ℝ) : |ramp b t| ≤ b :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem ramp_eq (h : |t| ≤ b) : ramp b t = t := by
  rw [ramp,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

theorem ramp_gain (hy : |a| ≤ r) (h t : ℝ) :
    2*a^2*ind (|t| ≤ h) ≤
      a * ramp (h+2*r) t + (-a) * ramp (h+2*r) (t-2*a) := by
  by_cases ht : |t| ≤ h
  · have h1 := hy.trans' (abs_nonneg a)
    have h2 : |t-2*a| ≤ h+2*r := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hy,abs_le.mp ht]
    rw [ind_of_true ht,ramp_eq (show |t| ≤ h+2*r by linarith),ramp_eq h2]
    exact le_of_eq (by ring)
  rw [ind_of_false ht,mul_zero,neg_mul,← sub_eq_add_neg,← mul_sub]
  rcases le_total 0 a with ha|ha
  · exact mul_nonneg ha (sub_nonneg.mpr (ramp_mono _ (by linarith)))
  exact mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr (ramp_mono _ (by linarith)))

def Near (x : I → ℝ) (t h : ℝ) (s : I → Bool) := |traceSum x s - t| ≤ h

noncomputable def test (x : I → ℝ) (t h r : ℝ) (s : I → Bool) :=
  ramp (h+2*r) (traceSum x s - t)

theorem ramp_corr (hx : |x i| ≤ r) (h t : ℝ) :
    (x i)^2 * prob (Near x t h) ≤
      mean (fun s => x i * sign (s i) * test x t h r s) := by
  let f := fun s => x i * sign (s i) * test x t h r s
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 2)
  rw [← mean_pair i f,prob_eq_mean,← mul_assoc,← mean_const_mul]
  apply mean_mono
  intro s
  have he : |x i*sign (s i)| ≤ r := by rw [abs_mul,sign_abs,mul_one]; exact hx
  have hs : (x i*sign (s i))^2 = (x i)^2 := by
    rw [← sq_abs,abs_mul,sign_abs,mul_one,sq_abs]
  have hg := ramp_gain he h (traceSum x s - t)
  rw [hs] at hg
  unfold f test
  rw [flip_sign,flip_trace,mul_neg,show traceSum x s - 2*(x i*sign (s i))-t =
    traceSum x s-t-2*(x i*sign (s i)) by ring]
  exact hg

end Bernoulli.Gap
