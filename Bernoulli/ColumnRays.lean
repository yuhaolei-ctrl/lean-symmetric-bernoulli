module

public import Bernoulli.SignedSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalizing a column by the square root of its diagonal magnitude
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

noncomputable def rootD (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :=
  √|edge A u k i|

noncomputable def ray (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :=
  (rootD A u k i)⁻¹ • col A u k i

theorem rootD_nn (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :
    0 ≤ rootD A u k i := sqrt_nonneg _

theorem rootD_sq (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :
    rootD A u k i ^ 2 = |edge A u k i| := sq_sqrt (abs_nonneg _)

theorem Site.diagonal (hi : Site A u K R L θ k i) :
    edge A u k i = θ * rootD A u k i ^ 2 := by rw [rootD_sq]; exact hi.diag

theorem Site.root_pos (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    0 < rootD A u k i := sqrt_pos_of_pos (hi.pos G)

theorem Site.root_upper (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    rootD A u k i ≤ K^6 * √L := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [rootD_sq,mul_pow,sq_sqrt G.pos.le,← pow_mul]
  exact hi.upper

theorem Site.root_lower (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    √L ≤ K^16 * rootD A u k i := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (rootD_nn _ _ _ _))
  rw [mul_pow,rootD_sq,sq_sqrt G.pos.le,← pow_mul]
  exact hi.lower.trans (G.fam.range.climb (by decide : 31 ≤ 16 * 2) (abs_nonneg _))

theorem Site.recover (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    rootD A u k i • ray A u k i = col A u k i := by
  rw [ray,smul_smul,mul_inv_cancel₀ (hi.root_pos G).ne',one_smul]

theorem Site.rms_ray (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    rms (ray A u k i) ≤ K^22 * √L := by
  have hp := G.hp
  have ha := hi.root_pos G
  have hh := mul_le_mul_of_nonneg_left (hi.root_lower G) (show 0 ≤ K^6 * √L by positivity)
  apply le_of_mul_le_mul_left _ ha
  rw [←abs_of_pos ha,←rms_smul,hi.recover G,abs_of_pos ha]
  refine hi.comp.2.trans ?_
  have he := congrArg (fun x => K^6 * x) (sq_sqrt G.pos.le)
  linarith only [hh,he]

theorem Site.ray_ne (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (hne : i ≠ j) : ray A u k i ≠ ray A u k j := by
  intro he
  have hx := congrArg (fun x => (bits A *ᵥ x) i) he
  simp only [ray,mulVec_smul,Pi.smul_apply,smul_eq_mul,G.fam.image_at G.pivot_ne (hi.ne G)
    (hi.off G),G.fam.image_off G.pivot_ne (hj.ne G) (hi.off G) hne,mul_zero] at hx
  exact mul_ne_zero (inv_ne_zero (hi.root_pos G).ne') (inv_ne_zero (hi.ne G)) hx

end Bernoulli.Pole
