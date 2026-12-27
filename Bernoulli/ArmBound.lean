module

public import Bernoulli.SeedPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds on the two adjugate columns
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
variable {H : Family A u K τ} {ht : Table A u K R}
set_option maxHeartbeats 500000
variable {θ σ φ ψ M : ℝ}
variable {G : Arena A u K τ R L b k}

theorem arm_size (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    rms (arm A u k i j) ≤ |edge A u k j| * rms (col A u k i) +
      |link A u k i j| * rms (col A u k j) := by
  unfold arm
  apply (rms_sub _ _).trans
  rw [rms_smul,rms_smul]

theorem arm_bound (hi : rms (col A u k i) ≤ a) (hj : rms (col A u k j) ≤ a)
    (hd : |edge A u k j| ≤ c) (hg : |link A u k i j| ≤ c) :
    rms (arm A u k i j) ≤ 2 * c * a := by
  apply (arm_size _ _ _ _ _).trans
  have h1 := mul_le_mul hd hi (rms_nn _) ((abs_nonneg _).trans hd)
  have h2 := mul_le_mul hg hj (rms_nn _) ((abs_nonneg _).trans hg)
  linarith only [h1,h2]

theorem Range.ramp (hR : Range n K τ) {p q : ℕ} (h : p < q) (hL : 0 ≤ L) :
    100 * (K^p * L) ≤ K^q * L := by
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hR.absorb h) hL

theorem Range.climb (hR : Range n K τ) {p q : ℕ} (h : p ≤ q) (hL : 0 ≤ L) :
    K^p * L ≤ K^q * L := mul_le_mul_of_nonneg_right (hR.pow h) hL

theorem Range.large_arm (hR : Range n K τ) (hL : 0 < L)
    (hi : rms (col A u k i) ≤ K^6 * L) (hj : rms (col A u k j) ≤ K^6 * L)
    (hdi : K^12 * L < |edge A u k i|) (hdj : K^12 * L < |edge A u k j|)
    (hg : |link A u k i j| ≤ K^9 * L) :
    50 * rms (arm A u k i j) ≤ |edge A u k i| * |edge A u k j| := by
  have h1 := (hg.trans (hR.climb (by decide : 9 ≤ 12) hL.le)).trans hdj.le
  have h2 := arm_bound hi hj le_rfl h1
  have h3 := (hR.ramp (by decide : 6 < 12) hL.le).trans hdi.le
  linarith only [h2,mul_le_mul_of_nonneg_right h3 (abs_nonneg (edge A u k j))]

theorem det2_error (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    |edge A u k i| * |edge A u k j| ≤ |det2 A u k i j| + |link A u k i j|^2 := by
  rw [←abs_mul,←abs_pow]
  exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans (abs_add_le _ _)

end Bernoulli.Pole
