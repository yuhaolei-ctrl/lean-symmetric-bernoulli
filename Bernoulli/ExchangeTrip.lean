module

public import Bernoulli.ReturnUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A source, an ordered pair of points and the frame they generate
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

@[ext] structure Trip (n : ℕ) where
  A : Sample (Idx n)
  L : Set (Vec n)
  P : Point n
  Q : Point n

abbrev Label := Bool × Bool × ℤ

noncomputable def codes (n : ℕ) (K : ℝ) : Finset Label :=
  univ ×ˢ (univ ×ˢ box (width n K))

def readTable (b : Label) (w : Base (Fin n)) := corner b.1 b.2.2 b.2.1 w

def destination (b : Label) (w : Base (Fin n)) (L : Set (Vec n)) : Scene n :=
  ⟨w.1,readTable b w,L⟩

noncomputable section
namespace Trip

variable (r : Trip n)

def src := original r.A r.L
def target := rebase r.src r.P r.Q
def lead := transported r.P r.Q (first r.A)
def trail := transported r.P r.Q (lastPoint r.A)
def info : Label := (r.P.b,r.Q.b,label r.src r.P r.Q)
def data : Base (Fin n) := (r.src.D,r.P.x,r.Q.x)

theorem target_eq : r.target = destination r.info r.data r.target.L := rfl

end Trip
end

structure Travels (r : Trip n) (H : Columns n) (l u v : ℕ) (K : ℝ) (M p : ℕ) : Prop where
  source : Pass H l u v r.A
  family : ∃ S F, Start r.A r.L K S F ∧ r.P ∈ F ∧ r.Q ∈ F
  lead : first r.A ≠ r.P
  diff : r.P ≠ r.Q
  size : Limited r.src K (first r.A) (lastPoint r.A) M
  marked : p = 1 ∨ Flag p r.target.L

variable {r s : Trip n}

namespace Travels
variable (h : Travels r H l u v K M p)
include h

theorem src_sound : Sound r.src := by obtain ⟨_,_,h,_,_⟩ := h.family; exact h.sound

theorem points : Valid r.src r.P ∧ Valid r.src r.Q := by
  obtain ⟨_,_,hf,hp,hq⟩ := h.family
  exact ⟨(hf.node _ hp).toValid,(hf.node _ hq).toValid⟩

theorem accepted : (table r.src r.P r.Q).det ≠ 0 ∧ Exchange.Outside H r.data := by
  obtain ⟨_,_,hf,hp,hq⟩ := h.family
  exact hf.exchange h.source hp hq h.lead h.diff

theorem code : r.info ∈ codes n K := by
  obtain ⟨_,_,hf,hp,hq⟩ := h.family
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
    hf.code hf.sound hf.budget hp hq⟩⟩

theorem moved : Motion (switchMat r.P r.Q) r.target r.src :=
  move_new h.src_sound h.points.1 h.points.2 h.accepted.1

theorem regular : Regular r.target (west r.P.x r.P.b) (east r.Q.x r.Q.b) := by
  obtain ⟨_,_,hf,hp,hq⟩ := h.family
  exact new_regular h.src_sound hf.toClique hp hq h.accepted.1

theorem eligible : Exchange.Eligible p (readTable r.info r.data) r.target.L :=
  ⟨h.regular.sound.complete,h.marked⟩

theorem possible : Possible r.target K (west r.P.x r.P.b) M r.lead ∧
    Possible r.target K (west r.P.x r.P.b) M r.trail := by
  obtain ⟨_,_,hf,hp,hq⟩ := h.family
  exact ⟨old_possible hf.toBased h.size hp h.moved,
    old_possible (hf.toBased.swap hf.sound) (h.size.swap hf.sound) hp h.moved⟩

end Travels

end Bernoulli.Plane
