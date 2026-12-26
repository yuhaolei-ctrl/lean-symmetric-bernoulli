module

public import Bernoulli.RampTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy on a coordinate set and correlation with a clipped test
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}

noncomputable def keep (T : Finset I) (x : I → ℝ) : I → ℝ := fun i => if i ∈ T then x i else 0
noncomputable def mass (T : Finset I) (x : I → ℝ) := ∑ i ∈ T, (x i)^2

omit [Fintype I] [DecidableEq I] in
theorem mass_nonneg (T : Finset I) (x : I → ℝ) : 0 ≤ mass T x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] [DecidableEq I] in
theorem mass_mono (h : T ⊆ U) (x : I → ℝ) : mass T x ≤ mass U x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem mass_le (T : Finset I) (x : I → ℝ) : mass T x ≤ energy x :=
  mass_mono (subset_univ _) _

theorem mass_compl (T : Finset I) (x : I → ℝ) :
    mass T x + mass Tᶜ x = energy x :=
  sum_add_sum_compl T (fun i => x i ^ 2)

theorem keep_energy (T : Finset I) (x : I → ℝ) : energy (keep T x) = mass T x := by
  rw [energy,mass,← sum_subset (subset_univ T) (f := fun i => (keep T x i)^2)
    (fun i _ hi => by simp [keep,hi])]
  exact sum_congr rfl fun i hi => by simp [keep,hi]

theorem keep_trace (T : Finset I) (x : I → ℝ) (s : I → Bool) :
    traceSum (keep T x) s = ∑ i ∈ T, x i * sign (s i) := by
  rw [traceSum,← sum_subset (subset_univ T) (f := fun i => keep T x i * sign (s i))
    (fun i _ hi => by simp [keep,hi])]
  exact sum_congr rfl fun i hi => by simp [keep,hi]

theorem keep_split (T : Finset I) (x : I → ℝ) :
    x - keep T x = keep Tᶜ x := by
  ext i
  by_cases h : i ∈ T <;> simp [keep,h]

theorem mass_test (hx : ∀ i ∈ T, |x i| ≤ r) (h t : ℝ) :
    mass T x * prob (Near x t h) ≤
      mean (fun s => traceSum (keep T x) s * test x t h r s) := by
  simp_rw [keep_trace,sum_mul]
  rw [mean_finset T (fun i s => x i * sign (s i) * test x t h r s),mass,sum_mul]
  exact sum_le_sum fun i hi => ramp_corr (hx i hi) h t

theorem abs_expectation (x : I → ℝ) :
    mean (fun s => |traceSum x s|) ≤ √(energy x) := by
  apply le_sqrt_of_sq_le
  refine (mean_sq_le _).trans ?_
  simp only [sq_abs,trace_variance,le_refl]

end Bernoulli.Gap
