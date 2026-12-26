module

public import Bernoulli.CapacitySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the residual form from its two special coordinates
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

noncomputable def planeWeight (z : Vec n) : ℝ := |z left|+|z right|
noncomputable def residualVec (X : Scene n) (Q : Point n) :=
  over X.C *ᵥ Q.z - over X.C *ᵥ pad (pad (solveCol X.D Q.x))

theorem base_lift (h : Sound X) (z : Fin n → ℝ) (i : Fin n) :
    (over X.C *ᵥ pad (pad z)) (ordinary i) = (bits X.D *ᵥ z) i := by
  rw [← over_bits]
  change (over X.C (ordinary i)) ⬝ᵥ pad (pad z) = _
  rw [split_dot,show topEntry (pad (pad z)) = 0 from rfl,mul_zero,zero_add]
  change rest (over X.C (ordinary i)) ⬝ᵥ pad z = _
  rw [split_dot,show topEntry (pad z) = 0 from rfl,mul_zero,zero_add]
  have he : rest (rest (over X.C (ordinary i))) = over (intBits X.D) i :=
    funext fun j => congrArg (Int.cast (R := ℝ)) (h.matrix i j)
  rw [he]
  rfl

theorem residual_zero (h : Sound X) (hq : Valid X Q) :
    rest (rest (residualVec X Q)) = 0 := by
  funext i
  change residualVec X Q (ordinary i) = 0
  rw [residualVec,Pi.sub_apply,hq.column,base_lift h,solveCol_eq h.core,sub_self]

theorem residual_pair (h : Sound X) (hp : Valid X P) (Q : Point n) :
    remnant X P Q = P.z ⬝ᵥ residualVec X Q := by
  rw [residualVec,dotProduct_sub,remnant,link]
  congr 1
  change _ = form X.C P.z (pad (pad (solveCol X.D Q.x)))
  rw [form_symm h.symm,form,dotProduct_comm,rest_dot,rest_dot]
  have he : rest (rest (over X.C *ᵥ P.z)) = colVec P.x := funext hp.column
  rw [he]
  rfl

theorem residual_split (h : Sound (original A L)) (hp : Valid (original A L) P)
    (hq : Valid (original A L) Q) :
    remnant (original A L) P Q = P.z left * remnant (original A L) (first A) Q +
      P.z right * remnant (original A L) (lastPoint A) Q := by
  rw [residual_pair h hp,residual_pair h (first_valid h),residual_pair h (last_valid h)]
  let z := residualVec (original A L) Q
  change P.z ⬝ᵥ z = P.z left * (Pi.single left 1 ⬝ᵥ z) + P.z right * (Pi.single right 1 ⬝ᵥ z)
  rw [single_one_dotProduct,single_one_dotProduct,split_dot,split_dot,show rest (rest z) = 0 from residual_zero h hq,
    dotProduct_zero,add_zero,add_comm]
  rfl

end Bernoulli.Plane
