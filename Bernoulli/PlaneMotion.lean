module

public import Bernoulli.PlaneSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral forms related by a change of the two special columns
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

abbrev MapR (n : ℕ) := Matrix (Idx n) (Idx n) ℝ
variable {U V' : MapR n}

structure Motion (U : MapR n) (X Y : Scene n) : Prop where
  unit : IsUnit U.det
  base : X.D = Y.D
  keep : ∀ i : Fin n, U *ᵥ axis (ordinary i) = axis (ordinary i)
  congr : Uᵀ * over Y.C * U = over X.C
  mem : ∀ z, U *ᵥ z ∈ Y.L ↔ z ∈ X.L

noncomputable def push (U : MapR n) (P : Point n) : Point n := ⟨U *ᵥ P.z,P.x,P.b⟩

namespace Motion
variable (m : Motion U X Y)
include m

theorem inj : Function.Injective U.mulVec :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr m.unit)

theorem onto (z : Vec n) : U *ᵥ U⁻¹ *ᵥ z = z := by
  rw [mulVec_mulVec,mul_nonsing_inv _ m.unit,one_mulVec]

theorem back (z : Vec n) : U⁻¹ *ᵥ U *ᵥ z = z := by
  rw [mulVec_mulVec,nonsing_inv_mul _ m.unit,one_mulVec]

theorem symm : Motion U⁻¹ Y X := by
  refine ⟨?_,m.base.symm,fun i => ?_,?_,fun z => ?_⟩
  · rw [det_nonsing_inv,Ring.inverse_eq_inv',isUnit_iff_ne_zero]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp m.unit)
  · exact m.inj ((m.onto _).trans (m.keep i).symm)
  · rw [← m.congr,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,mul_nonsing_inv _ m.unit,
      transpose_one,Matrix.one_mul,Matrix.mul_assoc,mul_nonsing_inv _ m.unit,Matrix.mul_one]
  rw [← m.mem,m.onto]

theorem pairing (z w : Vec n) : form Y.C (U *ᵥ z) (U *ᵥ w) = form X.C z w := by
  rw [form_change,m.congr]
  rfl

theorem comp {X' : Scene n} (k : Motion V' Y X') : Motion (V'*U) X X' := by
  refine ⟨by rw [det_mul]; exact k.unit.mul m.unit,m.base.trans k.base,fun i => ?_,?_,fun z => ?_⟩
  · rw [← mulVec_mulVec,m.keep,k.keep]
  · rw [transpose_mul,← m.congr,← k.congr]
    simp only [Matrix.mul_assoc]
  rw [← mulVec_mulVec,k.mem,m.mem]

theorem pull_push (P : Point n) : push U⁻¹ (push U P) = P := by
  exact Point.ext (m.back _) rfl rfl

theorem push_pull (P : Point n) : push U (push U⁻¹ P) = P := by
  exact Point.ext (m.onto _) rfl rfl

theorem point_inj : Function.Injective (push U) :=
  Function.LeftInverse.injective m.pull_push

end Motion

end Bernoulli.Plane
