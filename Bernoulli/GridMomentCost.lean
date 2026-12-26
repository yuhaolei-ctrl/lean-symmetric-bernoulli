module

public import Bernoulli.MomentBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the cost of all successive comparisons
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

open Real

noncomputable def ceiling (k s j : ℕ) := 8 * exp ((s:ℝ)*error k + 16*(1/2:ℝ)^j)

theorem ceiling_zero (k j : ℕ) : 8 ≤ ceiling k 0 j := by
  have h := add_one_le_exp (16*(1/2:ℝ)^j)
  unfold ceiling
  rw [Nat.cast_zero,zero_mul,zero_add]
  linarith [show 0 ≤ (1/2:ℝ)^j by positivity]

theorem ceiling_step (k s j : ℕ) :
    ((1+error k)*factor j) * ceiling k s (j+1) ≤ ceiling k (s+1) j := by
  have hc : 1+error k ≤ exp (error k) := by rw [add_comm]; exact add_one_le_exp _
  have hd : factor j ≤ exp (8*(1/2:ℝ)^j) := by rw [factor,add_comm]; exact add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hd (factor_pos j) (exp_pos _).le)
    (show 0 ≤ ceiling k s (j+1) by unfold ceiling; positivity)).trans_eq ?_
  unfold ceiling
  rw [← exp_add,mul_left_comm,← exp_add,pow_succ,Nat.cast_succ]
  ring_nf

theorem trim_step (P : Sample (Fin n) → Prop) (hp : p.Prime) (M k j : ℕ) :
    mean (fun B => ind (P (trim B) ∧ Eligible (intBits (trim B)) M k) *
      moment p M j (intBits B)) ≤
    ((1+error k)*factor j)*mean (fun A => ind (P A) * moment p M (j+1) (intBits A)) := by
  rw [moment_trim (fun A => P A ∧ Eligible (intBits A) M k),← mean_const_mul]
  apply mean_mono
  intro B
  by_cases he : P B ∧ Eligible (intBits B) M k
  · rw [ind_of_true he,ind_of_true he.1,one_mul,one_mul]
    exact bit_step B he.2 hp j
  rw [ind_of_false he,zero_mul]
  have hk := error_pos k
  exact mul_nonneg (mul_nonneg (by positivity) (factor_pos _))
    (mul_nonneg (ind_nonneg _) (moment_pos _ _ _ _))

end Bernoulli.Frame
