module

public import Bernoulli.ColumnFaithful
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Visible columns of a family based at the two original units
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

structure Start (A : Sample (Idx n)) (L : Set (Vec n)) (K S : ℝ) (F : Finset (Point n)) : Prop
    extends Based (original A L) K S (first A) (lastPoint A) F where
  budget : Budget n K
  sound : Sound (original A L)

namespace Start
variable (h : Start A L K S F)
include h

theorem bounded (hp : P ∈ F) (hq : Q ∈ F) :
    |form (intBits A) P.z Q.z| ≤ (Reverse.radius n:ℝ) :=
  (h.bound h.budget hp hq).trans h.budget.width

theorem light (hp : P ∈ F) : Light A P.z := by
  intro i
  rcases i with _|(_|i)
  · rw [← form_axis]
    exact h.bounded h.second hp
  · rw [← form_axis]
    exact h.bounded h.first hp
  exact ((congrArg abs ((h.node _ hp).column i)).le).trans (bit_limit _ _)

theorem fresh (ha : Pass H l u v A) (hp : P ∈ F) : Fresh (baseData A).1 P.x := by
  have hx := (h.node _ hp).toValid
  have hl : Complete (intBits A) L := h.sound.complete
  constructor
  · intro he
    refine hx.nonzero (faithful ha hl hx.mem hl.zero (h.light hp) (light_zero _)
      (h.bounded hp hp) ?_ ?_ ?_)
    · rw [form,mulVec_zero,dotProduct_zero,abs_zero]; positivity
    · rw [form,mulVec_zero,dotProduct_zero,abs_zero]; positivity
    intro i
    refine (hx.column i).trans ?_
    rw [he,mulVec_zero]
    rfl
  intro j he
  refine hx.nonunit j (faithful ha hl hx.mem (h.sound.axis_mem _) (h.light hp)
    (light_axis _ _) (h.bounded hp hp) ?_ ?_ ?_)
  · rw [bit_axis]
    exact bit_limit _ _
  · rw [form_symm (intBits_symmetric A),form_axis]
    exact h.light hp _
  intro i
  refine (hx.column i).trans ?_
  rw [he,over_bits,axis,mulVec_single_one]
  rfl

theorem unique (ha : Pass H l u v A) (hp : P ∈ F) (hq : Q ∈ F) (he : P.x = Q.x) :
    P = Q := by
  have hx := (h.node _ hp).toValid
  have hy := (h.node _ hq).toValid
  refine hx.ext hy (faithful ha h.sound.complete hx.mem hy.mem (h.light hp) (h.light hq)
    (h.bounded hp hp) (h.bounded hq hq) (h.bounded hp hq) ?_)
  exact fun i => (hx.column i).trans (he.symm ▸ (hy.column i).symm)

end Start

end Bernoulli.Plane
