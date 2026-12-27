module

public import Bernoulli.RayEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform forms of the entry and edge errors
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

theorem Failed.entry_coarse (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (hs : tone A u θ k i j = σ) :
    K^120 * |ray A u k i j - σ * aim A u θ k j| ≤ √L := by
  have hσ : Phase σ := hs ▸ tone_phase hi.phase A u k i j
  have he := (h.entry G hi hj hs).trans (rayDist_bound hi hj G hσ)
  have ha := G.fam.range.climb (by decide : 143 ≤ 150)
    (abs_nonneg (ray A u k i j - σ * aim A u θ k j))
  have hp := G.hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K^23)
  linarith only [ha,he]

theorem Failed.fit_coarse (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (hs : tone A u θ k i j = σ) :
    K^140 * |misfit A u θ σ k i j| ≤ L := by
  have hσ : Phase σ := hs ▸ tone_phase hi.phase A u k i j
  have he := (h.fit G hi hj hs).trans (mul_le_mul_of_nonneg_left
    (rayDist_bound hi hj G hσ) (sqrt_nonneg L))
  rw [mul_left_comm,←sq,sq_sqrt G.pos.le] at he
  have ha := G.fam.range.climb (by decide : 163 ≤ 170)
    (abs_nonneg (misfit A u θ σ k i j))
  have hp := G.hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K^23)
  linarith only [ha,he]

theorem Site.local_rays (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (σ : ℝ) :
    Local A k (ray A u k i - σ • ray A u k j) := by
  rw [ray,ray,smul_smul]
  exact G.fam.combo_local G.pivot_ne (hi.ne G) (hj.ne G) _ _

theorem Site.propagate (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (hs : b ≤ (#S:ℝ)) (p : ℕ) (ha : 0 ≤ a)
    (he : ∀ r ∈ S, K^p * |ray A u k i r - σ * ray A u k j r| ≤ a) :
    K^p * rayDist A u σ k i j ≤ K * a := by
  have hp := G.hp
  have hm : ∀ r ∈ S, |(ray A u k i - σ • ray A u k j) r| ≤ a / K^p := by
    intro r hr
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he r hr
  have hx := G.fam.propagate G.pivot (hi.local_rays hj G σ) (G.budget.trans hs)
    (by positivity) hm
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm] at hx
  exact hx

end Bernoulli.Pole
