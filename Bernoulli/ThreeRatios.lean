module

public import Bernoulli.RelativeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced diagonal and mixed entries expressed by the symmetric table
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
variable {Δ : ℝ}
variable {ht : Table A u K R} {hc : Corners A u k i j} {hs : Strong A u K k i j}
variable {F : Family A u K τ} {hR : Range n K τ}
variable {C₀ : Corners A u (head e) (lef e) (rig e)}
variable {B₀ : Triangle A u K R (head e) (lef e) (rig e)}

theorem Corners.left_ratio (h : Corners A u (head e) (lef e) (rig e)) :
    reduced A e (lef e) (lef e) = edge A u (head e) (rig e) /
      (det2 A u (head e) (lef e) (rig e) * (u (lef e))^2) :=
  (h.basis.l.reduced_eq (h.basis.invertible h.toData h.hk) _).trans h.column_diag

theorem Corners.right_ratio (h : Corners A u (head e) (lef e) (rig e)) :
    reduced A e (rig e) (rig e) = edge A u (head e) (lef e) /
      (det2 A u (head e) (lef e) (rig e) * (u (rig e))^2) := by
  rw [h.basis.r.reduced_eq (h.basis.invertible h.toData h.hk),h.swap.column_diag,
    h.det_swap h.hk h.hi h.hj]

theorem Corners.mixed_ratio (h : Corners A u (head e) (lef e) (rig e)) :
    reduced A e (lef e) (rig e) = -link A u (head e) (lef e) (rig e) /
      (det2 A u (head e) (lef e) (rig e) * (u (lef e) * u (rig e))) :=
  (h.basis.r.reduced_eq (h.basis.invertible h.toData h.hk) _).trans h.column_mixed

theorem Corners.cap_ratio (h : Corners A u (head e) (lef e) (rig e)) :
    reduced A e (head e) (head e) = edge A u (lef e) (rig e) /
      (det2 A u (head e) (lef e) (rig e) * (u (head e))^2) :=
  (h.basis.h.reduced_eq (h.basis.invertible h.toData h.hk) _).trans h.cap_diag

theorem Triangle.top (h : Triangle A u K R (head e) (lef e) (rig e))
    (hc : Corners A u (head e) (lef e) (rig e)) (hK : 0 < K) (ht : Table A u K R) :
    Plane.magnitude (frame A e) * |det2 A u (head e) (lef e) (rig e)| ≤ 2*R*K^2 := by
  have hb : R ≤ 2*R := by linarith only [ht.pos]
  rw [magnitude_eq,hc.left_ratio,hc.right_ratio,hc.mixed_ratio,sq,sq (u (rig e)),
    max_mul_of_nonneg _ _ (abs_nonneg _),max_mul_of_nonneg _ _ (abs_nonneg _)]
  refine max_le (top_ratio hc.det ((ht.bound _ _ h.hk h.hj).trans hb) hK h.hi h.hi)
    (max_le (top_ratio hc.det ((ht.bound _ _ h.hk h.hi).trans hb) hK h.hj h.hj) ?_)
  exact top_ratio hc.det (by rw [abs_neg]; exact h.link_bound hc.toData hK ht) hK h.hi h.hj

theorem Tall.nonzero (h : Tall A u R k i) (hr : 0 < R) : edge A u k i ≠ 0 := by
  intro he
  rw [Tall,he,abs_zero,mul_zero] at h
  exact hr.not_ge h

theorem Triangle.sizes (h : Triangle A u K R (head e) (lef e) (rig e))
    (hc : Corners A u (head e) (lef e) (rig e)) (hR : Range n K τ) (ht : Table A u K R) :
    Sizes A e := by
  have hb := h.top hc hR.pos ht
  constructor
  · rw [magnitude_eq,hc.left_ratio]
    exact lt_of_lt_of_le (abs_pos.mpr (div_ne_zero (h.kj.nonzero ht.pos)
      (mul_ne_zero hc.det (pow_ne_zero 2 hc.hi)))) (le_max_left _ _)
  · rw [hc.left_ratio]
    exact bottom_ratio hc.det h.kj hR h.hi hb
  · rw [hc.right_ratio]
    exact bottom_ratio hc.det h.ki hR h.hj hb
  rw [hc.cap_ratio]
  exact bottom_ratio hc.det h.ij hR h.hk hb

end Bernoulli.Pole
