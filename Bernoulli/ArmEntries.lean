module

public import Bernoulli.CornerArm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three coefficients of each corrected column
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

theorem Corners.column_image (h : Corners A u k i j) (r : Pos n) :
    (bits A *ᵥ corrected A u k i j) r =
      (det2 A u k i j * u i)⁻¹ *
        (edge A u k j * (spike u i r - spike u k r) -
         link A u k i j * (spike u j r - spike u k r)) := by
  rw [corrected,arm,mulVec_smul,mulVec_sub,mulVec_smul,mulVec_smul,
    h.image h.hk h.hi,h.image h.hk h.hj]
  rfl

theorem spike_ne (u : Full n) {i j : Pos n} (h : j ≠ i) : spike u i j = 0 :=
  Pi.single_eq_of_ne h _

theorem spike_self (u : Full n) (i : Pos n) : spike u i i = (u i)⁻¹ :=
  Pi.single_eq_same _ _

theorem Corners.column_off (h : Corners A u k i j) (hr : r ≠ k) (hi : r ≠ i) (hj : r ≠ j) :
    (bits A *ᵥ corrected A u k i j) r = 0 := by
  rw [h.column_image,spike_ne _ hr,spike_ne _ hi,spike_ne _ hj,sub_zero,
    mul_zero,mul_zero,sub_zero,mul_zero]

theorem Corners.column_diag (h : Corners A u k i j) :
    (bits A *ᵥ corrected A u k i j) i = edge A u k j / (det2 A u k i j * (u i)^2) := by
  rw [h.column_image,spike_self,spike_ne _ h.ki.symm,spike_ne _ h.ij,sub_zero,
    sub_zero,mul_zero,sub_zero]
  simp only [_root_.mul_inv_rev,div_eq_mul_inv,← inv_pow]
  ring

theorem Corners.column_mixed (h : Corners A u k i j) :
    (bits A *ᵥ corrected A u k j i) i =
      -link A u k i j / (det2 A u k i j * (u i * u j)) := by
  rw [h.swap.column_image,h.det_swap h.hk h.hi h.hj,h.link_symm h.hk h.hj h.hi,
    spike_self,spike_ne _ h.ki.symm,spike_ne _ h.ij,sub_zero,sub_zero,
    mul_zero,zero_sub]
  simp only [_root_.mul_inv_rev,div_eq_mul_inv]
  ring

theorem Corners.column_head (h : Corners A u k i j) :
    (bits A *ᵥ corrected A u k i j) k =
      (link A u k i j - edge A u k j) / (det2 A u k i j * (u i * u k)) := by
  rw [h.column_image,spike_self,spike_ne _ h.ki,spike_ne _ h.kj]
  simp only [_root_.mul_inv_rev,div_eq_mul_inv]
  ring

end Bernoulli.Pole
