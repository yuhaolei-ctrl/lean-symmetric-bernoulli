module

public import Bernoulli.PlanePalette
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common pairwise bound on points with comparable coordinates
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

def Near (γ : Gauge X) (P E : Point n) := γ.x P ≤ 2*γ.x E ∧ γ.y P ≤ 2*γ.y E

theorem near_refl (γ : Gauge X) (P : Point n) : Near γ P P :=
  ⟨by linarith only [γ.x0 P],by linarith only [γ.y0 P]⟩

theorem near_color (hc : color γ W P = color γ W E)
    (hp : 0 < γ.x P ∧ 0 < γ.y P) (he : 0 < γ.x E ∧ 0 < γ.y E) : Near γ P E :=
  ⟨shade_close hp.1 he.1 (congrArg Prod.fst hc),shade_close hp.2 he.2 (congrArg Prod.snd hc)⟩

theorem near_side (hp : Near γ P E) (hq : Near γ Q G) (hc : γ.x E * γ.y G ≤ 4*S) :
    γ.x P * γ.y Q ≤ 16*S := by
  have he := mul_le_mul hp.1 hq.2 (γ.y0 _) (mul_nonneg (by norm_num) (γ.x0 _))
  linarith only [he,hc]

theorem near_bound (hs : Sound X) (hk : Budget n K) (ht : 0 < S)
    (he : Valid X E) (hg : Valid X G) (hp : Valid X P) (hq : Valid X Q)
    (hl : |remnant X E E| ≤ S) (hr : |remnant X G G| ≤ S) (hc : |remnant X E G| ≤ S)
    (hu : Near γ P E) (hv : Near γ Q G) : |remnant X P Q| ≤ K*S := by
  have h1 := near_side hu hv (γ.cross he hg hl hr hc)
  rw [hs.rem_symm] at hc
  have h2 := near_side hv hu (γ.cross hg he hr hl hc)
  linarith only [γ.upper hp hq,h1,h2,mul_le_mul_of_nonneg_right hk.large ht.le,ht]

theorem Based.swap (h : Based X K S E G F) (hs : Sound X) :
    Based X K S G E F :=
  ⟨h.toClique,h.second,h.first,h.rr,h.ll,by rw [hs.rem_symm]; exact h.lr⟩

theorem Based.bounds (h : Based X K S E G F) (hs : Sound X)
    (hp : P = E ∨ P = G) (hq : Q = E ∨ Q = G) : |remnant X P Q| ≤ S := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact h.ll
  · exact h.lr
  · exact (h.swap hs).lr
  exact h.rr

def Limited (X : Scene n) (K : ℝ) (E G : Point n) (M : ℕ) :=
  ∀ S F, Based X K S E G F → #F ≤ M

theorem Limited.swap (h : Limited X K E G M) (hs : Sound X) : Limited X K G E M :=
  fun _ _ hh => h _ _ (hh.swap hs)

def Possible (X : Scene n) (K : ℝ) (W : Point n) (M : ℕ) (E : Point n) :=
  ∃ G S F, Based X K S E G F ∧ W ∈ F ∧ Limited X K E G M

theorem Possible.positive (h : Possible X K W M P) (γ : Gauge X) :
    0 < γ.x P ∧ 0 < γ.y P := by
  obtain ⟨_,_,_,hf,_,_⟩ := h
  exact γ.positive hf.toClique hf.first

end Bernoulli.Plane
