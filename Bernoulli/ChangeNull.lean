module

public import Bernoulli.ChangeDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null vectors of a singular exchange with a nonsingular retained block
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

theorem retained_null (hi : (retained X P).det ≠ 0) (hz : over (table X P Q) *ᵥ Z = 0)
    (ht : Z right = 0) : Z = 0 := by
  let r := Reverse.attach (label X P Q) (intCol Q.x)
  let d := pick (1:ℤ) Q.b
  change over (augment (retained X P) r d) *ᵥ Z = 0 at hz
  rw [over_aug] at hz
  have hh := aug_tail (over (retained X P)) (realVec r) (d:ℝ) Z
  rw [hz,show Z (inl ()) = 0 from ht,zero_smul,zero_add] at hh
  have he : Z ∘ inr = 0 := over_injective hi (hh.symm.trans (mulVec_zero _).symm)
  funext i
  rcases i with _ | i
  · exact ht
  exact congrFun he i

theorem Sound.singular_orthogonal (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hr : Valid X R) (hi : (retained X P).det ≠ 0) (hd : (table X P Q).det = 0)
    (hz : over (table X P Q) *ᵥ Z = 0) :
    Orthogonal Z (label X P R) (label X Q R) R.x := by
  have ht : (switchMat P Q).det = 0 := by
    by_contra he
    exact (table_det h hp hq).mpr he hd
  obtain ⟨w,hn,hw⟩ := exists_mulVec_eq_zero_iff.mpr ht
  have h1 := h.null hp hq hw
  have he : w right ≠ 0 := fun h0 => hn (retained_null hi h1 h0)
  have hh : w right • Z - Z right • w = 0 := by
    apply retained_null hi (Q := Q)
    · rw [mulVec_sub,mulVec_smul,mulVec_smul,hz,h1,smul_zero,smul_zero,sub_zero]
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  apply h.perp hp hq hr
  apply (smul_eq_zero.mp (show w right • (switchMat P Q *ᵥ Z) = 0 by
    rw [← mulVec_smul,sub_eq_zero.mp hh,mulVec_smul,hw,smul_zero])).resolve_left he

end Bernoulli.Plane
