module

public import Bernoulli.PlaneDistinct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the two special columns and recording the old points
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

def placed (P Q : Point n) : Idx n → Vec n :=
  Sum.elim (fun _ => Q.z) (Sum.elim (fun _ => P.z) (fun i => axis (ordinary i)))

noncomputable def switchMat (P Q : Point n) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of (fun i j => placed P Q j i)

noncomputable def table (X : Scene n) (P Q : Point n) : Form n :=
  block X.D P.x Q.x (pick 1 P.b) (label X P Q) (pick 1 Q.b)

noncomputable def retained (X : Scene n) (P : Point n) :=
  lowerBlock X.D P.x (pick 1 P.b)

noncomputable def record (X : Scene n) (P Q R : Point n) : Idx n → ℤ :=
  bar (label X P R) (label X Q R) R.x

theorem change_axis (P Q : Point n) (i : Idx n) :
    switchMat P Q *ᵥ axis i = placed P Q i := by
  rw [axis,mulVec_single_one]
  rfl

theorem pick_real (f : Bool) : ((pick 1 f:ℤ):ℝ) = bit f := by
  cases f <;> simp [pick]

theorem col_real (x : Col n) (i : Fin n) : (intCol x i:ℝ) = colVec x i :=
  congrFun (real_intCol x) i

theorem Sound.table_eq (h : Sound X) (hp : Valid X P) (hq : Valid X Q) :
    (switchMat P Q)ᵀ * over X.C * switchMat P Q = over (table X P Q) := by
  ext i j
  rw [← col_form]
  change form X.C (placed P Q i) (placed P Q j) = ((table X P Q i j:ℤ):ℝ)
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  · exact hq.self.trans (pick_real Q.b).symm
  · exact (form_symm h.symm Q.z P.z).trans (hp.cast_label hq h).symm
  · exact (form_symm h.symm Q.z (axis (ordinary j))).trans ((form_axis _ _).trans
      ((hq.column j).trans (col_real _ _).symm))
  · exact (hp.cast_label hq h).symm
  · exact hp.self.trans (pick_real P.b).symm
  · exact (form_symm h.symm P.z (axis (ordinary j))).trans ((form_axis _ _).trans
      ((hp.column j).trans (col_real _ _).symm))
  · exact (form_axis _ _).trans ((hq.column i).trans (col_real _ _).symm)
  · exact (form_axis _ _).trans ((hp.column i).trans (col_real _ _).symm)
  exact (form_units _ _).trans (congrArg (Int.cast (R := ℝ)) (h.matrix i j))

theorem Sound.record_eq (h : Sound X) (hp : Valid X P) (hq : Valid X Q) (hr : Valid X R) :
    (switchMat P Q)ᵀ *ᵥ over X.C *ᵥ R.z = realVec (record X P Q R) := by
  funext i
  change form X.C (placed P Q i) R.z = ((record X P Q R i:ℤ):ℝ)
  rcases i with _|(_|i)
  · exact (hq.cast_label hr h).symm
  · exact (hp.cast_label hr h).symm
  exact (form_axis _ _).trans ((hr.column i).trans (col_real _ _).symm)

end Bernoulli.Plane
