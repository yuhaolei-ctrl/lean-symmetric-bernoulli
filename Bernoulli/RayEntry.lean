module

public import Bernoulli.RelativeFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entrywise ray errors proportional to the actual distance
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

noncomputable def aim (A : Sample (Pos n)) (u : Full n) (θ : ℝ) (k j : Pos n) :=
  θ * rootD A u k j * u j

theorem Site.aim_lower (hj : Site A u K R L θ k j) (G : Arena A u K τ R L b k) :
    √L ≤ K^17 * |aim A u θ k j| := by
  rw [aim,abs_mul,abs_mul,hj.phase.abs,one_mul,abs_of_nonneg (rootD_nn _ _ _ _)]
  have hh := mul_le_mul_of_nonneg_left (hj.reg.weight G.hp)
    (mul_nonneg (show 0 ≤ K^16 by positivity) (rootD_nn A u k j))
  linarith only [hh,hj.root_lower G]

theorem ray_error (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (σ : ℝ) :
    rootD A u k i * |ray A u k i j - σ * aim A u θ k j| =
      |misfit A u θ σ k i j| * |u j| := by
  have he : rootD A u k i * ray A u k i j = link A u k i j * u j :=
    (congrFun (hi.recover G) j).trans (col_value (hj.ne G) _ _ _)
  rw [←abs_of_pos (hi.root_pos G),←abs_mul,←abs_mul,mul_sub,he,aim,misfit]
  congr 1
  ring

theorem Failed.entry (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (hs : tone A u θ k i j = σ) :
    K^150 * |ray A u k i j - σ * aim A u θ k j| ≤ rayDist A u σ k i j := by
  have hp := G.hp
  have hr := hi.root_pos G
  have hc := rayDist_nn A u σ k i j
  have hm := mul_le_mul (h.fit G hi hj hs) hj.reg.2 (abs_nonneg _) (by positivity)
  have hl := mul_le_mul_of_nonneg_right (hi.root_lower G)
    (mul_nonneg hc hp.le)
  have he : K^170 * (rootD A u k i * |ray A u k i j - σ * aim A u θ k j|) ≤
      K^17 * rootD A u k i * rayDist A u σ k i j := by
    rw [ray_error hi hj G]
    linarith only [hm,hl]
  have ha := G.fam.range.climb (by decide : 167 ≤ 170)
    (mul_nonneg hr.le (abs_nonneg (ray A u k i j - σ * aim A u θ k j)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K^17 * rootD A u k i)
  linarith only [he,ha]

theorem rayDist_bound (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (hσ : Phase σ) :
    rayDist A u σ k i j ≤ K^23 * √L := by
  apply (rms_sub _ _).trans
  rw [rms_smul,hσ.abs,one_mul]
  linarith only [hi.rms_ray G,hj.rms_ray G,G.fam.range.ramp
    (by decide : 22 < 23) (sqrt_nonneg L),show 0 ≤ K^22 * √L by positivity]

end Bernoulli.Pole
