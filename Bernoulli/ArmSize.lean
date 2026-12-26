module

public import Bernoulli.TriangleRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding corrected vector lengths without estimating an inverse determinant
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

theorem Strong.correction (hs : Strong A u K k i j) (hk : 0 < K) (hi : Regular K u i) :
    rms (corrected A u k i j) ≤ K^201 := by
  rw [corrected,rms_smul,_root_.mul_inv_rev,abs_mul,abs_inv (det2 _ _ _ _ _),mul_assoc]
  have hd : |det2 A u k i j|⁻¹ * rms (arm A u k i j) ≤ K^200 := by
    rw [← div_eq_inv_mul,div_le_iff₀ (abs_pos.mpr hs.det)]
    exact hs.fst
  refine (mul_le_mul (hi.inv_bound hk) hd
    (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (rms_nn _)) hk.le).trans_eq ?_
  ring

theorem Strong.cap_size (hs : Strong A u K k i j) (h : Corners A u k i j)
    (hR : Range n K τ) (hk : Regular K u k) (hi : Regular K u i) (hj : Regular K u j) :
    rms (cap A u k i j) ≤ K^205 := by
  have hp := hR.pos
  have he : rms (u i • corrected A u k i j) ≤ K^202 := by
    rw [rms_smul]
    exact (mul_le_mul hi.2 (hs.correction hp hi) (rms_nn _) hp.le).trans_eq (by ring)
  have hf : rms (u j • corrected A u k j i) ≤ K^202 := by
    rw [rms_smul]
    exact (mul_le_mul hj.2 ((hs.swap h).correction hp hj) (rms_nn _) hp.le).trans_eq (by ring)
  rw [cap,rms_smul]
  refine le_trans (mul_le_mul (hk.inv_bound hp) (rms_sub _ _) (rms_nn _) hp.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (rms_sub _ _) hf) hp.le) ?_
  rw [h.unit]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl he) le_rfl) hp.le) ?_
  have ha := hR.absorb (by decide : 203 < 205)
  have hb := hR.pow (by decide : 1 ≤ 203)
  rw [pow_one] at hb
  linarith only [ha,hb,hR.pos]

theorem Strong.both (hs : Strong A u K k i j) (h : Corners A u k i j)
    (hR : Range n K τ) (hi : Regular K u i) (hj : Regular K u j) :
    rms (corrected A u k i j) ≤ K^205 ∧ rms (corrected A u k j i) ≤ K^205 :=
  ⟨(hs.correction hR.pos hi).trans (hR.pow (by decide)),
    ((hs.swap h).correction hR.pos hj).trans (hR.pow (by decide))⟩

end Bernoulli.Pole
