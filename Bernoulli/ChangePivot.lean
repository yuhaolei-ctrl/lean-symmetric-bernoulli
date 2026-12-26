module

public import Bernoulli.ChangeNull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two scalar pivots of a proposed exchange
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

noncomputable def note (X : Scene n) (P Q : Point n) :=
  Reverse.attach (label X P Q) (intCol Q.x)

theorem Valid.pivot_eq (hp : Valid X P) :
    pivot (intBits X.D) (intCol P.x) (pick 1 P.b) = remnant X P P := by
  rw [pivot,pick_real,remnant,base_pair,link,hp.self]

theorem Valid.diff_eq (hp : Valid X P) (hq : Valid X Q) (h : Sound X) :
    Reverse.diff (intBits X.D) (intCol P.x) (note X P Q) = remnant X P Q := by
  change (label X P Q:ℝ) - pair (intBits X.D) (intCol P.x) (intCol Q.x) = _
  rw [hp.cast_label hq h,remnant,base_pair]

theorem Valid.kept (hp : Valid X P) (h : Sound X) (hr : remnant X P P ≠ 0) :
    (retained X P).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℝ),retained,lowerBlock,det_pivot (int_det_ne h.core),
    hp.pivot_eq]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (int_det_ne h.core)) hr

theorem Sound.first_pair (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hr : Valid X R) (hi : (retained X P).det ≠ 0) :
    pair (retained X P) (note X P Q) (note X P R) =
      basePair X.D Q.x R.x + remnant X P Q * remnant X P R / remnant X P P := by
  rw [retained,lowerBlock,schur (intBits_symmetric _) (int_det_ne h.core) hi,hp.diff_eq hq h,
    hp.diff_eq hr h,hp.pivot_eq,base_pair]
  rfl

theorem second_pivot (hi : (retained X P).det ≠ 0) (Q : Point n) :
    ((table X P Q).det:ℝ) =
      ((retained X P).det:ℝ) * (bit Q.b - pair (retained X P) (note X P Q) (note X P Q)) := by
  rw [← pick_real]
  exact det_pivot hi (note X P Q) (pick 1 Q.b)

theorem second_zero (hi : (retained X P).det ≠ 0) (hd : (table X P Q).det = 0) :
    pair (retained X P) (note X P Q) (note X P Q) = bit Q.b := by
  have he := second_pivot hi Q
  rw [hd,Int.cast_zero,eq_comm,mul_eq_zero] at he
  exact (sub_eq_zero.mp (he.resolve_left (Int.cast_ne_zero.mpr hi))).symm

theorem bit_whole (b : Bool) : Whole (bit b) := ⟨pick 1 b,pick_real b⟩

end Bernoulli.Plane
