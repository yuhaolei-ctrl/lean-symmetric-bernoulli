module

public import Bernoulli.SurfaceControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic sufficient criterion for an eligible completion
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
open Bernoulli.Exchange Bernoulli.Frame
variable {e : Transfer.Triple n ≃ Pos n} {p t₀ : Pos n} {b₀ : Fin n → ℝ}
set_option maxHeartbeats 500000
open Bernoulli.Plane
variable {P Q : Point n}

theorem BasisAt.ready (h : BasisAt A e v w z) (H : Data A u) (hR : Range n K τ)
    (hh : Regular K u (head e)) (hl : Regular K u (lef e)) (hr : Regular K u (rig e))
    (hv : rms v ≤ K^205) (hw : rms w ≤ K^205) (hz : rms z ≤ K^205) (hs : Sizes A e) :
    Transfer.Ready (K^500) (relabel e A) := by
  have hf := H.frame_fits (hh.ne hR.pos)
  have hd := h.invertible H (hh.ne hR.pos)
  have ha : (1:ℝ)^2 ≤ K^500 := by rw [one_pow]; exact one_le_pow₀ hR.one
  obtain ⟨h1,h2⟩ := units_weight A e
  change Qualified (K^500) (frame A e) (rowAt A e) ∧ Transfer.Light _ _
  refine ⟨⟨hf,hs.pos,h.upper hR hd hv hw,?_,?_,?_⟩,H.frame_light hR hh⟩
  · refine ⟨?_,?_,?_⟩
    · rw [left_coord]
      exact (h.l.energy_le hd).trans (hR.axis_energy hv)
    · rw [left_value]; exact hs.l
    rw [h1]; exact ha
  · refine ⟨?_,?_,?_⟩
    · rw [right_coord]
      exact (h.r.energy_le hd).trans (hR.axis_energy hw)
    · rw [right_value]; exact hs.r
    rw [h2]; exact ha
  change Modest (frame A e) (K^500) (extra A e)
  refine ⟨?_,?_,H.extra_weight hR hh hl hr⟩
  · rw [extra_coord]
    exact (h.h.energy_le hd).trans (hR.axis_energy hz)
  rw [extra_value hf]; exact hs.h

theorem Range.absorb (hR : Range n K τ) {a b : ℕ} (h : a < b) : 100*K^a ≤ K^b :=
  (hR.increase a).trans (hR.pow h)

theorem Range.spare (hR : Range n K τ) {a : ℕ} (h : 0 < a) : 100 ≤ K^a :=
  hR.big.trans (le_self_pow₀ hR.one h.ne')

end Bernoulli.Pole
