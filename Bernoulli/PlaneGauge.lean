module

public import Bernoulli.PlaneSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two nonnegative coordinates that bound the residual pairing
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}
variable {U V' : MapR n}

structure Gauge (X : Scene n) where
  x : Point n → ℝ
  y : Point n → ℝ
  x0 : ∀ P, 0 ≤ x P
  y0 : ∀ P, 0 ≤ y P
  self : ∀ {P}, Valid X P → |remnant X P P| ≤ x P * y P
  upper : ∀ {P Q}, Valid X P → Valid X Q → |remnant X P Q| ≤ x P * y Q + x Q * y P
  cross : ∀ {P Q} {s : ℝ}, Valid X P → Valid X Q →
    |remnant X P P| ≤ s → |remnant X Q Q| ≤ s → |remnant X P Q| ≤ s → x P * y Q ≤ 4*s

theorem positive_dot (a b c d : ℝ) :
    |a*c+b*d| ≤ √(a*a+b*b) * √(c*c+d*d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by nlinarith),sq_sqrt (by nlinarith)]
  nlinarith only [sq_nonneg (a*d-b*c)]

theorem definite_gauge {a b : Point n → ℝ}
    (h : ∀ P Q, Valid X P → Valid X Q → |remnant X P Q| = |a P * a Q + b P * b Q|) :
    Nonempty (Gauge X) := by
  let f := fun P => √(a P * a P + b P * b P)
  have hf (P) : 0 ≤ f P := sqrt_nonneg _
  have he (P) (hp : Valid X P) : |remnant X P P| = f P * f P := by
    rw [h P P hp hp,abs_of_nonneg (by nlinarith : 0 ≤ a P*a P + b P*b P)]
    exact (mul_self_sqrt (by nlinarith)).symm
  refine ⟨f,f,hf,hf,fun hp => (he _ hp).le,?_,?_⟩
  · intro P Q hp hq
    rw [h _ _ hp hq]
    exact (positive_dot _ _ _ _).trans (le_add_of_nonneg_right (mul_nonneg (hf _) (hf _)))
  intro P Q s hp hq h1 h2 _
  rw [he _ hp] at h1
  rw [he _ hq] at h2
  nlinarith only [h1,h2,sq_nonneg (f P-f Q),mul_self_nonneg (f P)]

theorem hyperbolic_cross {x y s : ℝ} (hs : 0 ≤ s)
    (hsum : |(x+y)/2| ≤ s) (hprod : |x*y| ≤ s*s) : |x| ≤ 4*s := by
  by_contra! h
  have hy : 2*s < |y| := by
    have hh := abs_sub (x+y) y
    rw [add_sub_cancel_right] at hh
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsum
    linarith only [hh,hsum,h]
  rw [abs_mul] at hprod
  nlinarith only [hprod,mul_lt_mul_of_pos_right h (lt_of_le_of_lt (by positivity) hy),
    mul_le_mul_of_nonneg_left hy.le hs,sq_nonneg s]

end Bernoulli.Plane
