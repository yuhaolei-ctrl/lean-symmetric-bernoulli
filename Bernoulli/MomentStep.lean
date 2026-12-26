module

public import Bernoulli.GridMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform estimate for one step in the moment recursion
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

theorem moment_diagonal (hp : p.Prime) (A : Mat I) (M k j : ℕ) :
    ∑ m ∈ Icc 1 M, damp p j m *
        (∑ e ∈ m.divisorsAntidiagonal, count A e.1 * ((1+error k)/((e.1:ℝ)*e.2^2))) ≤
      ((1+error k)*factor j)*moment p M (j+1) A := by
  let F := fun h t => damp p j (h*t) * (count A h * ((1+error k)/((h:ℝ)*t^2)))
  have hk := error_pos k
  have hf (h t : ℕ) (_ : 1 ≤ h) (_ : 1 ≤ t) : 0 ≤ F h t :=
    mul_nonneg (damp_pos _ _ _) (mul_nonneg count_pos (by positivity))
  refine le_trans ?_ ((diag_sum M F hf).trans ?_)
  · apply sum_le_sum
    intro m _
    rw [Finset.mul_sum]
    exact sum_le_sum fun e he => by unfold F; rw [(diag_bounds he).2.2.2.2]
  rw [moment,Finset.mul_sum]
  apply sum_le_sum
  intro h hh
  refine (sum_le_sum fun t ht =>
    transfer hp (mem_Icc.mp hh).1 (mem_Icc.mp ht).1 A j k).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (factor_sum hp M j) (mul_nonneg (by positivity)
    (mul_nonneg (damp_pos _ _ _) count_pos))).trans_eq ?_
  ring

theorem moment_step (he : Eligible A M k) (hp : p.Prime) (j : ℕ) (c : I → ℤ) (d : ℤ) :
    mean (fun x => mean (fun b => moment p M j (augment A (wordVec ℤ x+c) (pick 1 b+d)))) ≤
      ((1+error k)*factor j)*moment p M (j+1) A := by
  refine le_trans ?_ (moment_diagonal hp A M k j)
  simp_rw [moment,Cube.mean_finset,mean_const_mul]
  apply sum_le_sum
  intro m hm
  exact mul_le_mul_of_nonneg_left (price_count he (mem_Icc.mp hm).2 c d) (damp_pos _ _ _)

end Bernoulli.Frame
