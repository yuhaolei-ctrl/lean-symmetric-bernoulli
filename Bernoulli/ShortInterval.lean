module

public import Bernoulli.CutEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary concentration inequality for an interval of arbitrary width
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}

theorem ramp_bound (hh : 0 ≤ h) (hr : 0 ≤ r) (hx : ∀ i ∈ T, |x i| ≤ r)
    (hp : 0 < mass T x) (t : ℝ) :
    √(mass T x) * prob (Near x t h) ≤ h+2*r := by
  have hc : 0 ≤ h+2*r := by positivity
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.mpr hp)
  rw [← mul_assoc,mul_self_sqrt hp.le]
  refine (mass_test hx h t).trans ?_
  have he := mul_le_mul_of_nonneg_right (abs_expectation (keep T x)) hc
  rw [keep_energy,← mean_mul_const] at he
  refine le_trans (mean_mono ?_) he
  intro s
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ramp_abs hc _) (abs_nonneg _)

theorem interval_bound (hh : 0 ≤ h) (hx : ∀ i, |x i| ≤ h)
    (hp : 0 < energy x) (t : ℝ) : √(energy x) * prob (Near x t h) ≤ 3*h := by
  rw [show 3*h = h+2*h by ring]
  exact ramp_bound (T := univ) hh hh (fun i _ => hx i) hp t

theorem cannot_flip (hx : h < |x i|) (ha : Near x t h s) (hb : Near x t h (toggle i s)) :
    False := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  rw [flip_trace] at h2
  have ht : |x i*sign (s i)| ≤ h := abs_le.mpr (by constructor <;> linarith)
  rw [abs_mul,sign_abs,mul_one] at ht
  exact hx.not_ge ht

theorem paired (i : I) (P : (I → Bool) → Prop) :
    2*prob P ≤ 1 + prob (fun s => P s ∧ P (toggle i s)) := by
  have he : prob (fun s => P (toggle i s)) = prob P := prob_equiv (toggle i) fun _ => Iff.rfl
  rw [two_mul]
  have ha := prob_or_add_and P (fun s => P (toggle i s))
  rw [he] at ha
  exact ha.ge.trans (add_le_add (prob_le_one _) le_rfl)

theorem single_half (hh : 0 < h) (hv : (6*h)^2 ≤ energy x) (t : ℝ) :
    prob (Near x t h) ≤ 1/2 := by
  by_cases hx : ∀ i, |x i| ≤ h
  · have hb := interval_bound hh.le hx ((by positivity : 0 < (6*h)^2).trans_le hv) t
    have he := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le hv) (prob_nonneg (Near x t h))
    exact le_of_mul_le_mul_left ((he.trans hb).trans_eq (by ring)) (by positivity : 0 < 6*h)
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have ht := paired i (Near x t h)
  have he : prob (fun s => Near x t h s ∧ Near x t h (toggle i s)) = 0 :=
    prob_of_empty (fun _ h' => cannot_flip hi h'.1 h'.2)
  rw [he] at ht
  linarith only [ht]

end Bernoulli.Gap
