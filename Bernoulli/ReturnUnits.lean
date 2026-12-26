module

public import Bernoulli.PlaneClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both old units are possible reverse points in the target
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

theorem Limited.move (h : Limited X K E G M) (m : Motion U X Y) :
    Limited Y K (push U E) (push U G) M := by
  classical
  intro T V hv
  have h' := m.symm.based hv
  rw [m.pull_push,m.pull_push] at h'
  have he := h _ _ h'
  rwa [card_image_of_injective _ m.symm.point_inj] at he

theorem back_west (m : Motion (switchMat P Q) X Y) : transported P Q P = west P.x P.b := by
  apply Point.ext
  · change (switchMat P Q)⁻¹ *ᵥ P.z = axis left
    exact (congrArg ((switchMat P Q)⁻¹).mulVec (change_axis P Q left).symm).trans (m.back _)
  · rfl
  rfl

theorem back_east (m : Motion (switchMat P Q) X Y) : transported P Q Q = east Q.x Q.b := by
  apply Point.ext
  · change (switchMat P Q)⁻¹ *ᵥ Q.z = axis right
    exact (congrArg ((switchMat P Q)⁻¹).mulVec (change_axis P Q right).symm).trans (m.back _)
  · rfl
  rfl

theorem switch_units (x y : Col n) (f g : Bool) : switchMat (west x f) (east y g) = 1 := by
  ext i j
  change placed (west x f) (east y g) j i = _
  have hh : placed (west x f) (east y g) j = axis j := by
    rcases j with _|(_|j) <;> rfl
  rw [hh,axis,Pi.single_apply,Matrix.one_apply]

theorem new_regular (hs : Sound X) (h : Clique X K S F) (hp : P ∈ F) (hq : Q ∈ F)
    (hi : (table X P Q).det ≠ 0) :
    Regular (rebase X P Q) (west P.x P.b) (east Q.x Q.b) := by
  have hu := (h.node _ hp).toValid
  have hv := (h.node _ hq).toValid
  have m := move_new hs hu hv hi
  have hy := new_sound hs hu hv hi
  rw [← back_west m,← back_east m]
  have he := m.symm.valid hu
  have hg := m.symm.valid hv
  refine ⟨hy,he,hg,?_,(table_det hy he hg).mpr ?_⟩
  · unfold transported
    rw [m.symm.residual]
    exact h.normal hp
  change (switchMat (transported P Q P) (transported P Q Q)).det ≠ 0
  rw [back_west m,back_east m,switch_units,det_one]
  exact one_ne_zero

theorem old_possible (h : Based X K S E G F) (hl : Limited X K E G M)
    (hp : P ∈ F) (m : Motion (switchMat P Q) Y X) :
    Possible Y K (west P.x P.b) M (transported P Q E) := by
  classical
  rw [← back_west m]
  exact ⟨_,_,_,m.symm.based h,mem_image_of_mem _ hp,hl.move m.symm⟩

end Bernoulli.Plane
