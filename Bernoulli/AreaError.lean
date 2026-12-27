module

public import Bernoulli.MovedPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A perturbation inequality for the three-edge determinant
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

variable {a b c x y z t M d : ℝ}

noncomputable def halfThree (x y z : ℝ) := (x+y-z)/2
noncomputable def areaDet (x y z : ℝ) := x*y - (halfThree x y z)^2

structure Perturb (t M d x a : ℝ) : Prop where
  actual : |x| ≤ M
  ideal : |a| ≤ M
  diff : t * |x-a| ≤ d

theorem halfThree_le (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |halfThree x y z| ≤ 2*M := by
  rw [abs_le,halfThree]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,abs_le.mp hz]

theorem Perturb.cross (hx : Perturb t M d x a) (hy : Perturb t M d y b)
    (hz : Perturb t M d z c) (ht : 0 ≤ t) :
    Perturb t (2*M) (2*d) (halfThree x y z) (halfThree a b c) := by
  refine ⟨halfThree_le hx.actual hy.actual hz.actual,halfThree_le hx.ideal hy.ideal hz.ideal,?_⟩
  have hh {p q : ℝ} (h : t * |p-q| ≤ d) : |t * (p-q)| ≤ d := by
    rw [abs_mul,abs_of_nonneg ht]; exact h
  have he := halfThree_le (hh hx.diff) (hh hy.diff) (hh hz.diff)
  rw [←abs_of_nonneg ht,←abs_mul]
  apply le_trans (le_of_eq ?_) he
  congr 1
  unfold halfThree
  ring

theorem Perturb.prod (hx : Perturb t M d x a) (hy : Perturb t M d y b)
    (ht : 0 ≤ t) : t * |x*y - a*b| ≤ 2 * M * d := by
  have hh := abs_add_le (x * (y-b)) (b * (x-a))
  rw [show x * (y-b) + b * (x-a) = x*y - a*b by ring,abs_mul,abs_mul] at hh
  have hM := (abs_nonneg _).trans hx.actual
  have h1 := mul_le_mul hx.actual hy.diff (mul_nonneg ht (abs_nonneg _)) hM
  have h2 := mul_le_mul hy.ideal hx.diff (mul_nonneg ht (abs_nonneg _)) hM
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hh ht]

theorem Perturb.area (hx : Perturb t M d x a) (hy : Perturb t M d y b)
    (hz : Perturb t M d z c) (ht : 0 ≤ t) :
    t * |areaDet x y z - areaDet a b c| ≤ 10 * M * d := by
  have hc := hx.cross hy hz ht
  have hu := abs_sub (x*y - a*b) (halfThree x y z ^ 2 - halfThree a b c ^ 2)
  rw [show x*y - a*b - (halfThree x y z ^ 2 - halfThree a b c ^ 2) =
    areaDet x y z - areaDet a b c by unfold areaDet; ring,sq,sq] at hu
  linarith only [mul_le_mul_of_nonneg_left hu ht,hx.prod hy ht,hc.prod hc ht]

end Bernoulli.Pole
