module

public import Bernoulli.ResidualVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common scale and a clique criterion using only one point at a time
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
variable {γ : Gauge X} {α β ε δ : ℝ} {M : ℕ}
variable {ζ : ℤ × ℤ}
variable {b₀ : Bool}
variable {r s : Trip n} {B : Label} {w : Base (Fin n)} {Zs : Finset (Trip n)}
open Bernoulli.Profile
variable {L₀ : Form n} {T₀ : MapR n} {a₁ a₂ : Idx n → ℤ}
variable {d₀ : ℕ}
variable {o : Source n} {Z : Finset (Source n)}
variable {w₁ w₂ : Unit ⊕ Idx n → Bool}

noncomputable def residual (A : Sample (Idx n)) (P Q : Point n) :=
  remnant (original A ∅) P Q

noncomputable def magnitude (A : Sample (Idx n)) :=
  max |residual A (first A) (first A)| (max |residual A (lastPoint A) (lastPoint A)|
    |residual A (first A) (lastPoint A)|)

theorem size_ll (A : Sample (Idx n)) : |residual A (first A) (first A)| ≤ magnitude A :=
  le_max_left _ _

theorem size_lr (A : Sample (Idx n)) : |residual A (first A) (lastPoint A)| ≤ magnitude A :=
  le_max_of_le_right (le_max_right _ _)

theorem size_rr (A : Sample (Idx n)) : |residual A (lastPoint A) (lastPoint A)| ≤ magnitude A :=
  le_max_of_le_right (le_max_left _ _)

theorem residual_symm (A : Sample (Idx n)) (P Q : Point n) : residual A P Q = residual A Q P := by
  change form (intBits A) P.z Q.z - basePair (baseData A).1 P.x Q.x =
    form (intBits A) Q.z P.z - basePair (baseData A).1 Q.x P.x
  rw [form_symm (intBits_symmetric A),base_symm]

theorem size_rl (A : Sample (Idx n)) : |residual A (lastPoint A) (first A)| ≤ magnitude A := by
  rw [residual_symm]
  exact size_lr _

theorem size_nonneg (A : Sample (Idx n)) : 0 ≤ magnitude A :=
  (abs_nonneg _).trans (size_ll _)

theorem residual_abs (h : Sound (original A L)) (hp : Valid (original A L) P)
    (hq : Valid (original A L) Q) (hl : |residual A (first A) Q| ≤ T)
    (hr : |residual A (lastPoint A) Q| ≤ T) :
    |residual A P Q| ≤ planeWeight P.z*T := by
  change |remnant (original A L) P Q| ≤ _
  rw [residual_split h hp hq,planeWeight,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))

theorem residual_close (h : Sound (original A L)) (hp : Valid (original A L) P)
    (hq : Valid (original A L) Q) (hp' : planeWeight P.z ^ 2 ≤ K)
    (hq' : planeWeight Q.z ^ 2 ≤ K) :
    |residual A P Q| ≤ K*magnitude A := by
  have he : planeWeight P.z * planeWeight Q.z ≤ K := by
    nlinarith only [hp',hq',sq_nonneg (planeWeight P.z - planeWeight Q.z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (size_nonneg A))
  rw [mul_assoc]
  refine residual_abs h hp hq ?_ ?_
  · rw [residual_symm]
    exact residual_abs h hq (first_valid h) (size_ll _) (size_rl _)
  rw [residual_symm]
  exact residual_abs h hq (last_valid h) (size_lr _) (size_rr _)

end Bernoulli.Plane
