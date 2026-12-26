module

public import Bernoulli.Rebase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering both the original frame and the chosen pair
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

noncomputable def transported (P Q : Point n) (R : Point n) := push (switchMat P Q)⁻¹ R

theorem inverse_from_units (A : Sample (Idx n)) (m : Motion U X Y) :
    switchMat (push U (first A)) (push U (lastPoint A)) = U := by
  have he (i : Idx n) : placed (push U (first A)) (push U (lastPoint A)) i = U *ᵥ axis i := by
    rcases i with _|(_|i)
    · rfl
    · rfl
    exact (m.keep i).symm
  ext i j
  change placed (push U (first A)) (push U (lastPoint A)) j i = _
  rw [he,axis,mulVec_single_one]
  rfl

theorem Motion.unique_source {X' : Scene n} (m : Motion U X Y) (k : Motion U X' Y) :
    X = X' := by
  have hd := m.base.trans k.base.symm
  have hc := over_inj (m.congr.symm.trans k.congr)
  have hl : X.L = X'.L := Set.ext fun z => (m.mem z).symm.trans (k.mem z)
  cases X
  cases X'
  congr

theorem original_unique {A' : Sample (Idx n)} {L' : Set (Vec n)}
    (h : original A L = original A' L') : A = A' ∧ L = L' := by
  refine ⟨?_,congrArg Scene.L h⟩
  have he : intBits A = intBits A' := congrArg Scene.C h
  have hm : bits A = bits A' := by rw [← over_bits,he,over_bits]
  exact sample_ext fun i j => bit_injective (congrArg
    (fun B : Matrix (Idx n) (Idx n) ℝ => B i j) hm)

theorem recovery {A' : Sample (Idx n)} {L' : Set (Vec n)}
    (m : Motion (switchMat P Q) X (original A L))
    (k : Motion (switchMat R W) X (original A' L'))
    (he : transported P Q (first A) = transported R W (first A'))
    (hg : transported P Q (lastPoint A) = transported R W (lastPoint A')) :
    A = A' ∧ L = L' ∧ P.z = R.z ∧ Q.z = W.z := by
  have hi := inverse_from_units A m.symm
  unfold transported at he hg
  rw [he,hg,inverse_from_units A' k.symm] at hi
  have hm := m.symm
  rw [← hi] at hm
  obtain ⟨ha,hl⟩ := original_unique (hm.unique_source k.symm)
  have hu : switchMat R W = switchMat P Q := by
    rw [← nonsing_inv_nonsing_inv _ k.unit,hi,nonsing_inv_nonsing_inv _ m.unit]
  refine ⟨ha,hl,?_,?_⟩
  · exact congrArg (fun T : MapR n => T.col left) hu.symm
  exact congrArg (fun T : MapR n => T.col right) hu.symm

end Bernoulli.Plane
