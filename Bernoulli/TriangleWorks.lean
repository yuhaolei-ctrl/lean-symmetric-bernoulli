module

public import Bernoulli.ThreeRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A successful triangle contributes to the counting score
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

theorem Triangle.ready (h : Triangle A u K R (head e) (lef e) (rig e))
    (H : Family A u K τ) (ht : Table A u K R) (hs : Strong A u K (head e) (lef e) (rig e)) :
    Transfer.Ready (K^500) (relabel e A) := by
  have hc := h.corners H.toData H.range.pos ht.pos hs
  have hv := hs.both hc H.range h.hi h.hj
  exact hc.basis.ready H.toData H.range h.hk h.hi h.hj hv.1 hv.2
    (hs.cap_size hc H.range h.hk h.hi h.hj) (h.sizes hc H.range ht)

theorem Triangle.works (h : Triangle A u K R k i j) (H : Family A u K τ)
    (ht : Table A u K R) (hs : Strong A u K k i j) : Works (K^500) A k i j := by
  have he : head (Transfer.select k i j) = k :=
    select_pivot (h.ki.ne ht.pos) (h.kj.ne ht.pos)
  have hi : lef (Transfer.select k i j) = i := select_left (h.ij.ne ht.pos)
  have hj : rig (Transfer.select k i j) = j := select_right _ _ _
  exact Triangle.ready (e := Transfer.select k i j) (K := K) (R := R)
    (by rwa [he,hi,hj]) H ht (by rwa [he,hi,hj])

theorem Triangle.failure (h : Triangle A u K R k i j) (H : Family A u K τ)
    (ht : Table A u K R) (hw : ¬Works (K^500) A k i j) :
    K^200 * |det2 A u k i j| ≤ max (rms (arm A u k i j)) (rms (arm A u k j i)) := by
  by_contra! hf
  have hd : det2 A u k i j ≠ 0 := by
    intro hz
    rw [hz,abs_zero,mul_zero] at hf
    exact (le_max_of_le_left (rms_nn _)).not_gt hf
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hf
  exact hw (h.works H ht ⟨hd,ha.le,hb.le⟩)

end Bernoulli.Pole
