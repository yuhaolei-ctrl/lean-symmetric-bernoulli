module

public import Bernoulli.PlaneMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting a clique with its pairings unchanged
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

namespace Motion
variable (m : Motion U X Y)
include m

theorem column (z : Vec n) (i : Fin n) :
    (over Y.C *ᵥ U *ᵥ z) (ordinary i) = (over X.C *ᵥ z) (ordinary i) := by
  rw [← form_axis,← form_axis,← m.pairing,m.keep]

theorem valid (h : Valid X P) : Valid Y (push U P) := by
  refine ⟨(m.mem _).mpr h.mem,fun i => (m.column _ i).trans (h.column i),
    (m.pairing _ _).trans h.self,?_,?_⟩
  · exact fun he => h.nonzero (m.inj (he.trans (mulVec_zero _).symm))
  exact fun i he => h.nonunit i (m.inj (he.trans (m.keep i).symm))

theorem links (P Q : Point n) : link Y (push U P) (push U Q) = link X P Q := m.pairing _ _

theorem residual (P Q : Point n) : remnant Y (push U P) (push U Q) = remnant X P Q := by
  rw [remnant,remnant,m.links,m.base]
  rfl

theorem member (h : Member X K S P) : Member Y K S (push U P) := by
  refine ⟨m.valid h.toValid,?_,?_⟩
  · rw [← m.base]
    exact h.short
  rw [m.residual]
  exact h.lower

open scoped Classical in
theorem clique (h : Clique X K S F) : Clique Y K S (F.image (push U)) := by
  refine ⟨h.positive,h.upper,?_,?_⟩
  · intro P hp
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    exact m.member (h.node _ hp')
  intro P hp Q hq
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hq
  rw [m.residual]
  exact h.close _ hp' _ hq'

open scoped Classical in
theorem based (h : Based X K S E G F) :
    Based Y K S (push U E) (push U G) (F.image (push U)) :=
  ⟨m.clique h.toClique,mem_image_of_mem _ h.first,mem_image_of_mem _ h.second,
    by rw [m.residual]; exact h.ll,by rw [m.residual]; exact h.rr,
    by rw [m.residual]; exact h.lr⟩

end Motion

end Bernoulli.Plane
