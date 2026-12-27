module

public import Bernoulli.RayIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the self error in the determinant estimate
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
variable {hi : Site A u K R L θ k i} {hj : Site A u K R L θ k j}

theorem Failed.precise (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (hs : tone A u θ k i j = σ) :
    K^200 * |link A u k i j| * |misfit A u θ σ k i j| ≤
      K^18 * L * √L * rayDist A u σ k i j + K^6 * L * |misfit A u θ σ k i j| := by
  have hσ : Phase σ := hs ▸ tone_phase hi.phase A u k i j
  have hd := h.det G
  rw [corner_factor hi hj hs] at hd
  have he := arm_precise hj hi G σ
  rw [rayDist_swap hσ,misfit_swap (h.sym G)] at he
  have hp := G.hp
  refine le_trans ?_ (hd.trans (max_le (arm_precise hi hj G σ) he))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg (rootD_nn _ _ _ _) (rootD_nn _ _ _ _)))
    (abs_nonneg _)) (by positivity)

theorem Range.absorb_fit (hR : Range n K τ) (hL : 0 < L) (ha : 0 ≤ a)
    (hl : L ≤ K^9 * c)
    (he : K^200 * c * a ≤ K^18 * L * √L * d + K^6 * L * a) :
    K^170 * a ≤ √L * d := by
  have hp := hR.pos
  have h1 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K^200 * a)
  have h2 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K^9)
  have h3 : K^200 * a ≤ K^27 * (√L * d) + K^15 * a := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [h1,h2]
  have h4 := hR.ramp (by decide : 197 < 200) ha
  have h5 := hR.climb (by decide : 15 ≤ 197) ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K^27)
  linarith only [h3,h4,h5,show 0 ≤ K^197 * a by positivity]

theorem Failed.fit (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (hs : tone A u θ k i j = σ) :
    K^170 * |misfit A u θ σ k i j| ≤ √L * rayDist A u σ k i j :=
  G.fam.range.absorb_fit G.pos (abs_nonneg _) h.low (h.precise G hi hj hs)

end Bernoulli.Pole
