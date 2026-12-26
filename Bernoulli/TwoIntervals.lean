module

public import Bernoulli.ShortInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound for two intervals away from the coordinate axes
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}

def TwoNear (x : I → ℝ) (a b h : ℝ) (s : I → Bool) :=
  Near x a h s ∨ Near x b h s

def Apart (x : I → ℝ) (h : ℝ) :=
  (12*h)^2 ≤ energy x ∧ ∀ i, (6*h)^2 ≤ mass (univ.erase i) x

theorem midpoint (ha : Near x a h s) (hb : Near x b h (toggle i s)) :
    Near (keep (univ.erase i) x) ((a+b)/2) h s := by
  have he : traceSum x s = x i*sign (s i) + traceSum (keep (univ.erase i) x) s := by
    rw [keep_trace,traceSum,add_sum_erase _ (fun j => x j * sign (s j)) (mem_univ i)]
  have hh := abs_le.mp ha
  have hj := abs_le.mp hb
  rw [flip_trace] at hj
  exact abs_le.mpr (by constructor <;> linarith only [he,hh,hj])

theorem two_flip (hx : h < |x i|) (ha : TwoNear x a b h s)
    (hb : TwoNear x a b h (toggle i s)) :
    Near (keep (univ.erase i) x) ((a+b)/2) h s := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (cannot_flip hx ha hb).elim
  · exact midpoint ha hb
  · rw [add_comm]; exact midpoint ha hb
  exact (cannot_flip hx ha hb).elim

theorem two_intervals (hh : 0 < h) (hv : Apart x h) (a b : ℝ) :
    prob (TwoNear x a b h) ≤ 3/4 := by
  by_cases hx : ∀ i, |x i| ≤ h
  · have bound (t : ℝ) : prob (Near x t h) ≤ 1/4 := by
      have hb := interval_bound hh.le hx ((by positivity : 0 < (12*h)^2).trans_le hv.1) t
      have he := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hv.1) (prob_nonneg (Near x t h))
      exact le_of_mul_le_mul_left ((he.trans hb).trans_eq (by ring)) (by positivity : 0 < 12*h)
    exact (prob_or_le (Near x a h) (Near x b h)).trans
      ((add_le_add (bound a) (bound b)).trans (by norm_num))
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hs : (6*h)^2 ≤ energy (keep (univ.erase i) x) := by rw [keep_energy]; exact hv.2 i
  have hp := paired i (TwoNear x a b h)
  have ht := hp.trans (add_le_add le_rfl ((prob_mono fun _ he =>
    two_flip hi he.1 he.2).trans (single_half hh hs _)))
  linarith only [ht]

end Bernoulli.Gap
