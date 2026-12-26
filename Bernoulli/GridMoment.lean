module

public import Bernoulli.WeightSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial moment of the weighted count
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

theorem damp_mul (hp : p.Prime) (hh : 1 ≤ h) (ht : 1 ≤ t) (j : ℕ) :
    damp p j (h*t) ≤ damp p j h * damp p j t := by
  rw [damp,damp,damp,Nat.cast_mul,mul_pow,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (boost_mul hp hh ht) (by positivity)

noncomputable def moment (p M j : ℕ) (A : Mat I) : ℝ :=
  ∑ m ∈ Icc 1 M, damp p j m * count A m

theorem moment_pos (p M j : ℕ) (A : Mat I) : 0 ≤ moment p M j A :=
  sum_nonneg fun _ _ => mul_nonneg (damp_pos _ _ _) count_pos

theorem moment_relabel {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ I) :
    moment p M j A = moment p M j (A.submatrix e e) := by
  unfold moment
  exact sum_congr rfl fun m _ => congrArg (_ * ·) (count_relabel A e m)

theorem moment_base (p M : ℕ) (hs : Aᵀ = A) (hj : 2*Fintype.card I+4 ≤ j) :
    moment p M j A ≤ 8 := by
  have he (m : ℕ) (hm : m ∈ Icc 1 M) :
      damp p j m * count A m ≤ 2*(1/(m:ℝ)^2) := by
    have hu := (mem_Icc.mp hm).1
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hu
    have hv : damp p j m ≤ 2*(m:ℝ)^2 / (m:ℝ)^(2*Fintype.card I+4) :=
      div_le_div₀ (by positivity) (boost_le hu) (by positivity) (pow_le_pow_right₀ hm' hj)
    refine (mul_le_mul hv (count_bound hs hu) count_pos (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  refine (sum_le_sum he).trans ?_
  rw [← Finset.mul_sum]
  linarith only [inv_squares M]

theorem transfer (hp : p.Prime) (hh : 1 ≤ h) (ht : 1 ≤ t) (A : Mat I) (j k : ℕ) :
    damp p j (h*t) * (count A h * ((1+error k)/((h:ℝ)*t^2))) ≤
      (1+error k) * (damp p (j+1) h * count A h) * (damp p j t / (t:ℝ)^2) := by
  have := error_pos k
  refine (mul_le_mul_of_nonneg_right (damp_mul hp hh ht j) (mul_nonneg count_pos
    (by positivity))).trans_eq ?_
  simp only [damp,pow_succ]
  ring

end Bernoulli.Frame
