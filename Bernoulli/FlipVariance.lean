module

public import Bernoulli.TripleReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moments of signed sums by a single coordinate flip
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}

noncomputable def traceSum (x : I → ℝ) (s : I → Bool) := ∑ i, x i * sign (s i)

omit [Fintype I] in
theorem flip_here (s : I → Bool) (i : I) : toggle i s i = !(s i) := by
  change (s i ^^ decide (i = i)) = !(s i)
  simp

omit [Fintype I] in
theorem flip_away (s : I → Bool) (hj : j ≠ i) : toggle i s j = s j := by
  change (s j ^^ decide (j = i)) = s j
  simp [hj]

omit [Fintype I] in
theorem flip_sign (s : I → Bool) (i : I) :
    sign (toggle i s i) = -sign (s i) := by
  rw [flip_here]
  cases s i <;> norm_num [sign]

theorem flip_trace (x : I → ℝ) (s : I → Bool) (i : I) :
    traceSum x (toggle i s) = traceSum x s - 2*(x i*sign (s i)) := by
  unfold traceSum
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => x j * sign (s j))
    (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, x j * sign (toggle i s j) =
      ∑ j ∈ univ.erase i, x j * sign (s j) :=
    sum_congr rfl fun j hj => by rw [flip_away _ (mem_erase.mp hj).1]
  rw [he,flip_sign]
  ring

omit [DecidableEq I] in
theorem sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

theorem mean_pair (i : I) (f : (I → Bool) → ℝ) :
    mean (fun s => f s + f (toggle i s)) = 2*mean f := by
  rw [mean_add,two_mul]
  congr 1
  exact mean_equiv (toggle i) (fun _ => rfl)

theorem trace_corr (x : I → ℝ) (i : I) :
    mean (fun s => x i * sign (s i) * traceSum x s) = (x i)^2 := by
  let f := fun s => x i * sign (s i) * traceSum x s
  have he (s) : f s + f (toggle i s) = 2*(x i)^2 := by
    unfold f
    rw [flip_trace,flip_sign]
    cases s i <;> norm_num [sign] <;> ring
  have hm := mean_pair i f
  simp_rw [he,mean_const] at hm
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hm.symm

theorem trace_variance (x : I → ℝ) :
    mean (fun s => (traceSum x s)^2) = energy x := by
  have he (s) : (traceSum x s)^2 = ∑ i, x i * sign (s i) * traceSum x s := by
    rw [← sum_mul,sq]
    rfl
  simp_rw [he]
  rw [mean_sum (fun i s => x i * sign (s i) * traceSum x s)]
  exact sum_congr rfl fun i _ => trace_corr x i

end Bernoulli.Gap
