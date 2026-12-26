module

public import Bernoulli.ArmSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing all residual magnitudes after clearing the common determinant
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

theorem clear_det (hΔ : Δ ≠ 0) (a b : ℝ) :
    |a / (Δ*b)| * |Δ| = |a/b| := by
  rw [mul_comm Δ b,← div_div,abs_div _ Δ,div_mul_cancel₀ _ (abs_ne_zero.mpr hΔ)]

theorem top_ratio (hΔ : Δ ≠ 0) (ha : |a| ≤ 2*R) (hK : 0 < K)
    (hi : Regular K u i) (hj : Regular K u j) :
    |a / (Δ*(u i*u j))| * |Δ| ≤ 2*R * K^2 := by
  rw [clear_det hΔ,div_eq_mul_inv,_root_.mul_inv_rev,abs_mul,abs_mul,sq]
  exact mul_le_mul ha (mul_le_mul (hj.inv_bound hK) (hi.inv_bound hK) (abs_nonneg _) hK.le)
    (by positivity) ((abs_nonneg _).trans ha)

theorem Range.room (hR : Range n K τ) :
    2*(sizeR n)^10 * K^4 ≤ ((n:ℝ)+1)^100 := by
  have ha : sizeR n ≤ ((n:ℝ)+1)^2 := by
    rw [sizeR]
    linarith only [hR.n100,sq_nonneg (n:ℝ)]
  have hn := hR.n100
  have hb : K ≤ (n:ℝ)+1 := by linarith only [hR.k_le]
  have hc : (2:ℝ) ≤ n+1 := by linarith only [hn]
  have hp := hR.pos
  refine (mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ (size_pos n).le ha 10)
    (pow_nonneg (size_pos n).le _) (by positivity))
    (pow_le_pow_left₀ hp.le hb 4) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_succ',← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hn]) (by decide)

theorem bottom_ratio (hΔ : Δ ≠ 0) (ha : R ≤ sizeR n^10 * |a|)
    (hR : Range n K τ) (hi : Regular K u i) (hb : b*|Δ| ≤ 2*R*K^2) :
    b ≤ |a / (Δ*(u i)^2)| * ((n:ℝ)+1)^100 := by
  have hu := hi.ne hR.pos
  have he : |a| ≤ |a / (u i)^2| * K^2 := by
    rw [abs_div,abs_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi.2 2)
      (div_nonneg (abs_nonneg _) (sq_nonneg _)))
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 (abs_ne_zero.mpr hu))).symm.le
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hΔ)
  rw [mul_right_comm _ (((n:ℝ)+1)^100),clear_det hΔ]
  refine hb.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR.room (abs_nonneg _))
  have ht := mul_le_mul_of_nonneg_left he (pow_nonneg (size_pos n).le 10)
  linarith only [mul_le_mul_of_nonneg_right (ha.trans ht) (sq_nonneg K)]

end Bernoulli.Pole
