module

public import Bernoulli.PlaneChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The determinant and inverse pairing after a change of frame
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

theorem table_det (h : Sound X) (hp : Valid X P) (hq : Valid X Q) :
    (table X P Q).det ≠ 0 ↔ (switchMat P Q).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℝ),← over_det,← h.table_eq hp hq,det_mul,det_mul,det_transpose,
    mul_ne_zero_iff,mul_ne_zero_iff]
  exact ⟨fun h => h.2,fun hi => ⟨⟨hi,isUnit_iff_ne_zero.mp (over_unit h.inv)⟩,hi⟩⟩

theorem Sound.record_of (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hr : Valid X R) (he : switchMat P Q *ᵥ Z = R.z) :
    over (table X P Q) *ᵥ Z = realVec (record X P Q R) := by
  rw [← h.table_eq hp hq,← mulVec_mulVec,he,← mulVec_mulVec,h.record_eq hp hq hr]

theorem restore_link (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hr : Valid X R) (he : switchMat P Q *ᵥ Z = W.z) :
    realVec (record X P Q R) ⬝ᵥ Z = link X R W := by
  rw [← h.record_eq hp hq hr,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,he]
  exact h.link_symm _ _

theorem Sound.pair_record (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hr : Valid X R) (hw : Valid X W) (hi : (table X P Q).det ≠ 0) :
    pair (table X P Q) (record X P Q R) (record X P Q W) = link X R W := by
  have ht := (table_det h hp hq).mp hi
  have he : switchMat P Q *ᵥ (switchMat P Q)⁻¹ *ᵥ W.z = W.z := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),one_mulVec]
  rw [pair,inv_solved hi (h.record_of hp hq hw he)]
  exact restore_link h hp hq hr he

theorem Sound.null (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (he : switchMat P Q *ᵥ Z = 0) :
    over (table X P Q) *ᵥ Z = 0 := by
  rw [← h.table_eq hp hq,← mulVec_mulVec,he,mulVec_zero]

theorem Sound.perp (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hr : Valid X R) (he : switchMat P Q *ᵥ Z = 0) :
    Orthogonal Z (label X P R) (label X Q R) R.x := by
  change realVec (record X P Q R) ⬝ᵥ Z = 0
  rw [← h.record_eq hp hq hr,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,he,zero_dotProduct]

end Bernoulli.Plane
