module

public import Bernoulli.PaddedInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two explicit integer functionals for the ordinary inverse block
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}
variable {w : Unit ⊕ I → ℤ} {a : ℤ} {x y : I → ℤ}

noncomputable def innerInv (A : Mat I) := (over A)⁻¹

theorem one_correction (ha : A.det ≠ 0) (hd : (augment A v d).det ≠ 0) :
    Correction (unborder (innerInv (augment A v d))) (innerInv A) := by
  refine ⟨LinearMap.pi (fun _ : Bool => pin A v),?_⟩
  intro y he
  have hy : pin A v y = 0 := congrFun he false
  rw [innerInv,rest_mul,inv_solved hd (pad_equation (solve ha y) (pin_zero ha hy) d)]
  rfl

theorem two_correction (ha : A.det ≠ 0)
    (hc : (augment (augment A v d) w a).det ≠ 0) :
    Correction (unborder (unborder (innerInv (augment (augment A v d) w a)))) (innerInv A) := by
  refine ⟨LinearMap.pi (fun b : Bool => pin A (if b then rest w else v)),?_⟩
  intro y he
  have hy : pin A v y = 0 := congrFun he false
  have hz : pin A (rest w) y = 0 := congrFun he true
  have h1 := pad_equation (solve ha y) (pin_zero ha hy) d
  have h2 : realVec w ⬝ᵥ pad (innerInv A *ᵥ realVec y) = 0 := by
    rw [rest_dot]
    exact pin_zero ha hz
  rw [rest_mul,rest_mul,innerInv,inv_solved hc (pad_equation h1 h2 a)]
  rfl

theorem inner_bits (B : Sample I) : innerInv (intBits B) = (bits B)⁻¹ := by
  rw [innerInv,← cast_bits]
  rfl

omit [DecidableEq I] in
theorem pad_pair (T : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ) (x y : I → ℝ) :
    pad x ⬝ᵥ T *ᵥ pad y = x ⬝ᵥ unborder T *ᵥ y := by
  rw [split_dot,show topEntry (pad x) = 0 from rfl,zero_mul,zero_add,rest_mul]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem real_attach_sub (c : ℤ) (x y : I → ℤ) :
    realVec (attach c x - attach c y) = pad (realVec (x-y)) := by
  funext i
  cases i with
  | inl i => simp [attach,realVec,pad]
  | inr i => rfl

theorem one_patch (C : Mat (Unit ⊕ Fin n)) (a : ℤ) (x y z : Fin n → Bool) :
    pair C (attach a (intCol x)-attach a (intCol z))
      (attach a (intCol y)-attach a (intCol z)) =
      patch (unborder (innerInv C)) x y z := by
  rw [pair,real_attach_sub,real_attach_sub,pad_pair,realVec_sub,realVec_sub,
    real_intCol,real_intCol,real_intCol]
  rfl

theorem two_patch (C : Mat (Unit ⊕ Unit ⊕ Fin n)) (a b : ℤ) (x y z : Fin n → Bool) :
    pair C (attach b (attach a (intCol x))-attach b (attach a (intCol z)))
      (attach b (attach a (intCol y))-attach b (attach a (intCol z))) =
      patch (unborder (unborder (innerInv C))) x y z := by
  rw [pair,real_attach_sub,real_attach_sub,real_attach_sub,real_attach_sub,pad_pair,pad_pair,
    realVec_sub,realVec_sub,real_intCol,real_intCol,real_intCol]
  rfl

end Bernoulli.Reverse
