module

public import Bernoulli.SurfaceReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Determinants and adjugate combinations attached to an ordered triple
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

noncomputable def det2 (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :=
  edge A u k i * edge A u k j - (link A u k i j)^2

noncomputable def arm (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :=
  edge A u k j • col A u k i - link A u k i j • col A u k j

noncomputable def corrected (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :=
  (det2 A u k i j * u i)⁻¹ • arm A u k i j

noncomputable def cap (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :=
  (u k)⁻¹ • (u - u i • corrected A u k i j - u j • corrected A u k j i)

structure Corners (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) : Prop
    extends Data A u where
  hk : u k ≠ 0
  hi : u i ≠ 0
  hj : u j ≠ 0
  ki : k ≠ i
  kj : k ≠ j
  ij : i ≠ j
  det : det2 A u k i j ≠ 0

theorem Data.det_swap (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    det2 A u k j i = det2 A u k i j := by
  rw [det2,det2,H.link_symm hk hj hi,mul_comm]

theorem Corners.swap (h : Corners A u k i j) : Corners A u k j i :=
  ⟨h.toData,h.hk,h.hj,h.hi,h.kj,h.ki,h.ij.symm,
    by rw [h.det_swap h.hk h.hi h.hj]; exact h.det⟩

theorem arm_pivot (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    arm A u k i j k = 0 := by
  rw [arm,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,col_zero,col_zero,smul_zero,smul_zero,sub_zero]

theorem Corners.arm_at (h : Corners A u k i j) :
    arm A u k i j i = det2 A u k i j * u i := by
  rw [arm,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,det2,
    col_value h.hi A k i,link_diag,col_value h.hi A k j,h.link_symm h.hk h.hj h.hi]
  ring

theorem Corners.arm_other (h : Corners A u k i j) : arm A u k i j j = 0 := by
  rw [arm,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    col_value h.hj A k i,col_value h.hj A k j,link_diag]
  ring

theorem corrected_zero (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    corrected A u k i j k = 0 := by
  rw [corrected,Pi.smul_apply,arm_pivot,smul_zero]

theorem Corners.own (h : Corners A u k i j) : corrected A u k i j i = 1 := by
  rw [corrected,Pi.smul_apply,smul_eq_mul,h.arm_at,inv_mul_cancel₀ (mul_ne_zero h.det h.hi)]

theorem Corners.other (h : Corners A u k i j) : corrected A u k i j j = 0 := by
  rw [corrected,Pi.smul_apply,h.arm_other,smul_zero]

end Bernoulli.Pole
