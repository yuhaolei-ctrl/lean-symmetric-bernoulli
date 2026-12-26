module

public import Bernoulli.AxisTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subtracting a signed old column from an admissible column
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}
variable {z : I → ℤ} {X : I → Bool} {d₀ : ℤ} {x₀ : Fin n → Bool}

def shift (A : Sample I) (X : I → Bool) (i : I) (d : ℤ) :=
  intCol X - d • intCol (oldCol A i)

omit [Fintype I] [DecidableEq I] in
theorem shift_formula (A : Sample I) (X : I → Bool) (i j : I) (d : ℤ) :
    shift A X i d j = intCol X j - d*intCol (oldCol A i) j := by
  simp [shift]

omit [Fintype I] [DecidableEq I] in
theorem shift_bound (hd : |d₀| ≤ 1) (A : Sample I) (X : I → Bool) (i j : I) :
    |shift A X i d₀ j| ≤ 3 := by
  rw [shift_formula,abs_le]
  rw [abs_le] at hd
  cases h : X j <;> cases h' : oldCol A i j <;> simp [intCol,h,h'] <;> omega

omit [Fintype I] [DecidableEq I] in
theorem shift_ne (hf : Fresh A X) (i : I) :
    shift A X i d₀ ≠ 0 := by
  intro he
  by_cases hd' : d₀ = 1
  · rw [shift,hd',one_smul,sub_eq_zero] at he
    exact hf.2 i (intCol_inj he)
  apply hf.1
  ext j
  have ht := congrFun he j
  rw [shift_formula] at ht
  cases h : X j
  · rfl
  cases h' : oldCol A i j <;> simp [intCol,h,h'] at ht
  omega

theorem mixed_old (hA : ¬BitSingular A) (X : I → Bool) (i : I) :
    dualPair A (intCol X) (intCol (oldCol A i)) = bit (X i) := by
  rw [dualPair,real_intCol,real_intCol]
  change colVec X ⬝ᵥ solveCol A (oldCol A i) = _
  rw [solveCol_old hA,dotProduct_single,mul_one]
  rfl

theorem shift_quad (hA : ¬BitSingular A) (X : I → Bool) (i : I) (d : ℤ) :
    dualPair A (shift A X i d) (shift A X i d) =
      quad A X - 2*(d:ℝ)*bit (X i) + (d:ℝ)^2*bit (A s(i,i)) := by
  let y := intCol (oldCol A i)
  let x := intCol X
  have he : dualPair A x y = bit (X i) := mixed_old hA X i
  have ht : dualPair A y y = bit (A s(i,i)) := (dual_self _ _).trans (quad_old hA i)
  have hx : dualPair A x x = quad A X := dual_self _ _
  change dualPair A (x-d • y) (x-d • y) = _
  rw [dual_sub,dual_symm A x,dual_sub,dual_symm A (d • y) (x-d • y),dual_sub,dual_smul,
    dual_scale,dual_symm A x (d • y),dual_smul,dual_symm A y x,he,ht,hx]
  ring

end Bernoulli.Gap
