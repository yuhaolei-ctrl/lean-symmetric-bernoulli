module

public import Bernoulli.EdgeTone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Exact adjugate expansion in terms of the signed difference of two rays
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

theorem rayDist_nn (A : Sample (Pos n)) (u : Full n) (σ : ℝ) (k i j : Pos n) :
    0 ≤ rayDist A u σ k i j := rms_nn _

theorem rayDist_swap (hσ : Phase σ) (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    rayDist A u σ k j i = rayDist A u σ k i j := by
  have he : ray A u k j - σ • ray A u k i =
      (-σ) • (ray A u k i - σ • ray A u k j) := by
    rw [smul_sub,smul_smul,neg_mul,← sq,hσ.square,neg_smul,neg_smul,one_smul]
    abel
  rw [rayDist,rayDist,he,rms_smul,abs_neg,hσ.abs,one_mul]

theorem misfit_swap (he : link A u k i j = link A u k j i) (θ σ : ℝ) :
    misfit A u θ σ k j i = misfit A u θ σ k i j := by
  rw [misfit,misfit,he,mul_comm (rootD A u k j)]

theorem arm_expand (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (σ : ℝ) :
    arm A u k i j = (θ * rootD A u k j ^ 2 * rootD A u k i) •
        (ray A u k i - σ • ray A u k j) -
      misfit A u θ σ k i j • col A u k j := by
  rw [arm,misfit,hj.diagonal,←hi.recover G,←hj.recover G]
  ext r
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem arm_precise (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (σ : ℝ) :
    rms (arm A u k i j) ≤ K^18 * L * √L * rayDist A u σ k i j +
      K^6 * L * |misfit A u θ σ k i j| := by
  rw [arm_expand hi hj G σ]
  apply (rms_sub _ _).trans
  rw [rms_smul,rms_smul,abs_mul,abs_mul,hi.phase.abs,one_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (rootD_nn _ _ _ _),rootD_sq]
  have hL := G.pos
  have ha : |edge A u k j| * rootD A u k i ≤ K^18 * L * √L := by
    exact (mul_le_mul hj.upper (hi.root_upper G) (rootD_nn _ _ _ _) (by positivity)).trans_eq
      (by ring)
  refine add_le_add (mul_le_mul_of_nonneg_right ha (rayDist_nn _ _ _ _ _ _)) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hj.comp.2 (abs_nonneg _)

end Bernoulli.Pole
