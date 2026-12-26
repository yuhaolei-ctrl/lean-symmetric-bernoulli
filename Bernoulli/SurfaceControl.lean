module

public import Bernoulli.FrameEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the common residual scale from the three corrected vectors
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

theorem Data.extra_coord_bound (H : Data A u) (hR : Range n K τ) (hh : Regular K u (head e))
    (i : Idx n) (hi : Regular K u (e (inr i))) :
    |(extra A e).z i| ≤ K^2 := by
  have he := H.frame_solution (hh.ne hR.pos) i
  have hp := hh.ne hR.pos
  have hz : (extra A e).z i = (-u (head e))⁻¹ * u (e (inr i)) := by
    rw [he,inv_mul_cancel_left₀ (neg_ne_zero.mpr hp)]
  rw [hz,abs_mul,abs_inv,abs_neg,← abs_inv,sq]
  exact mul_le_mul (hh.inv_bound hR.pos) hi.2 (abs_nonneg _) hR.pos.le

theorem Data.extra_weight (H : Data A u) (hR : Range n K τ) (hh : Regular K u (head e))
    (hl : Regular K u (lef e)) (hr : Regular K u (rig e)) :
    planeWeight (extra A e).z ^ 2 ≤ K^500 := by
  have ha := H.extra_coord_bound hR hh left hl
  have hb := H.extra_coord_bound hR hh right hr
  have hc : planeWeight (extra A e).z ≤ K^3 := by
    rw [planeWeight]
    have he : 100*K^2 ≤ K^3 := hR.increase 2
    linarith only [ha,hb,he,sq_nonneg K]
  exact (pow_le_pow_left₀ (by unfold planeWeight; positivity) hc 2).trans
    (by rw [← pow_mul]; exact hR.pow (by decide))

structure Sizes (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) : Prop where
  pos : 0 < magnitude (frame A e)
  l : magnitude (frame A e) ≤ |reduced A e (lef e) (lef e)| * ((n:ℝ)+1)^100
  r : magnitude (frame A e) ≤ |reduced A e (rig e) (rig e)| * ((n:ℝ)+1)^100
  h : magnitude (frame A e) ≤ |reduced A e (head e) (head e)| * ((n:ℝ)+1)^100

theorem magnitude_eq (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    magnitude (frame A e) = max |reduced A e (lef e) (lef e)|
      (max |reduced A e (rig e) (rig e)| |reduced A e (lef e) (rig e)|) := by
  rw [magnitude,left_value,right_value,mixed_value]

theorem BasisAt.upper (h : BasisAt A e v w z) (hR : Range n K τ) (hd : ¬BitSingular (base A e))
    (hv : rms v ≤ K^205) (hw : rms w ≤ K^205) :
    magnitude (frame A e) ≤ K^500 * n := by
  rw [magnitude_eq,h.l.reduced_eq hd,h.r.reduced_eq hd,h.r.reduced_eq hd]
  exact max_le (hR.row_bound hv _ _) (max_le (hR.row_bound hw _ _) (hR.row_bound hw _ _))

theorem units_weight (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    planeWeight (first (frame A e)).z = 1 ∧ planeWeight (lastPoint (frame A e)).z = 1 := by
  simp [first,lastPoint,west,east,axis,planeWeight,right,left]

end Bernoulli.Pole
