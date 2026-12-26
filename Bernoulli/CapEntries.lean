module

public import Bernoulli.ArmEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The corrected pivot and the remaining diagonal of the reduced matrix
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

theorem Corners.cap_at (h : Corners A u k i j) : cap A u k i j k = 1 := by
  rw [cap,Pi.smul_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    corrected_zero,corrected_zero,smul_zero,smul_zero,sub_zero,sub_zero,smul_eq_mul,
    inv_mul_cancel₀ h.hk]

theorem Corners.cap_left (h : Corners A u k i j) : cap A u k i j i = 0 := by
  rw [cap,Pi.smul_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    h.own,h.swap.other,smul_zero,smul_eq_mul,smul_eq_mul,mul_one,sub_self,sub_zero,mul_zero]

theorem Corners.cap_right (h : Corners A u k i j) : cap A u k i j j = 0 := by
  rw [cap,Pi.smul_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    h.other,h.swap.own,smul_zero,smul_eq_mul,smul_eq_mul,mul_one,sub_zero,sub_self,mul_zero]

theorem Corners.cap_image (h : Corners A u k i j) (r : Pos n) :
    (bits A *ᵥ cap A u k i j) r = (u k)⁻¹ *
      (0 - u i * (bits A *ᵥ corrected A u k i j) r - u j * (bits A *ᵥ corrected A u k j i) r) := by
  rw [cap,mulVec_smul,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,mem_nullSpace.mp h.kernel]
  rfl

theorem Corners.cap_off (h : Corners A u k i j) (hr : r ≠ k) (hi : r ≠ i) (hj : r ≠ j) :
    (bits A *ᵥ cap A u k i j) r = 0 := by
  rw [h.cap_image,h.column_off hr hi hj,h.swap.column_off hr hj hi,mul_zero,mul_zero,
    sub_zero,sub_zero,mul_zero]

theorem Corners.cap_diag (h : Corners A u k i j) :
    (bits A *ᵥ cap A u k i j) k = edge A u i j / (det2 A u k i j * (u k)^2) := by
  rw [h.cap_image,h.column_head,h.swap.column_head,h.det_swap h.hk h.hi h.hj,
    h.link_symm h.hk h.hj h.hi,h.edge_eq h.hk h.hi h.hj]
  field_simp [h.hk,h.hi,h.hj,h.det]
  ring

theorem outside (e : Transfer.Triple n ≃ Pos n) (i : Fin n) :
    ord e i ≠ head e ∧ ord e i ≠ lef e ∧ ord e i ≠ rig e := by
  simp [ord,head,lef,rig,left,right,ordinary]

theorem Corners.basis (h : Corners A u (head e) (lef e) (rig e)) :
    BasisAt A e (corrected A u (head e) (lef e) (rig e))
      (corrected A u (head e) (rig e) (lef e)) (cap A u (head e) (lef e) (rig e)) := by
  constructor
  · refine left_surface h.own h.other (corrected_zero _ _ _ _ _) ?_
    ext i
    obtain ⟨ha,hb,hc⟩ := outside e i
    exact h.column_off ha hb hc
  · refine right_surface h.swap.other h.swap.own (corrected_zero _ _ _ _ _) ?_
    ext i
    obtain ⟨ha,hb,hc⟩ := outside e i
    exact h.swap.column_off ha hc hb
  refine head_surface h.cap_left h.cap_right h.cap_at ?_
  ext i
  obtain ⟨ha,hb,hc⟩ := outside e i
  exact h.cap_off ha hb hc

end Bernoulli.Pole
