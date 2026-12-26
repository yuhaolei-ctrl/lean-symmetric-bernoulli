module

public import Bernoulli.ChangePrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every permitted ordered pair gives a nonsingular accepted frame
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

namespace Start
variable (h : Start A L K S F)
include h

theorem attempt (ha : Pass H l u v A)
    (hp : P ∈ F) (hq : Q ∈ F) (hr : R ∈ F) (hn : P ≠ Q) :
    Attempt (baseData A).1 P.x Q.x R.x (pick 1 P.b) (label (original A L) P Q)
      (pick 1 Q.b) (label (original A L) P R) (label (original A L) Q R) := by
  refine ⟨fun hd => ⟨h.distinct ha hp hq hn,hd,h.singular_choice h.sound h.budget hp hq hd,?_⟩,
    h.full_choice h.sound h.budget hp hq hr⟩
  exact fun _ hw => h.sound.singular_orthogonal (h.node _ hp).toValid (h.node _ hq).toValid
    (h.node _ hr).toValid (h.kept h.sound hp) hd hw

theorem advance {H' : Columns n} {u' : ℕ}
    (ha : Pass H l u v A) (hp : P ∈ F) (hq : Q ∈ F) (hr : R ∈ F) (hn : P ≠ Q)
    (h0 : ¬Fault H' u' l (baseData A).1 P.x R.x) :
    (table (original A L) P Q).det ≠ 0 ∧ ¬H' (baseData A).1 P.x Q.x :=
  success h0 (h.label_bound h.sound h.budget hp hq) (h.label_bound h.sound h.budget hp hr)
    (h.label_bound h.sound h.budget hq hr) (h.attempt ha hp hq hr hn)

theorem exchange (ha : Pass H l u v A) (hp : P ∈ F) (hq : Q ∈ F)
    (hn : first A ≠ P) (hd : P ≠ Q) :
    (table (original A L) P Q).det ≠ 0 ∧ ¬H (baseData A).1 P.x Q.x := by
  have h0 : ¬ Fault H v l (baseData A).1 P.x (first A).x :=
    (h.advance ha h.first hp h.second hn (H' := spin (Fault H v l)) (u' := u) ha.ready).2
  exact h.advance ha hp hq h.first hd h0

end Start

theorem unchanged (A : Sample (Idx n)) (L : Set (Vec n)) :
    table (original A L) (first A) (lastPoint A) = intBits A := by
  have hm : label (original A L) (first A) (lastPoint A) = pick 1 (mutualBit A) := by
    change ⌊form (intBits A) (axis left) (axis right)⌋ = _
    rw [form_symm (intBits_symmetric A),form_units,Int.floor_intCast]
    rfl
  rw [table,hm]
  exact (base_corner A).symm

end Bernoulli.Plane
