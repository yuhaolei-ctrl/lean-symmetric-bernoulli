module

public import Bernoulli.LargeDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure forces a lower bound on each remaining diagonal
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

structure BoundedSite (A : Sample (Pos n)) (u : Full n) (K R L : ℝ) (k i : Pos n) : Prop
    extends Stalk A u K R L k i where
  upper : |edge A u k i| ≤ K^12 * L

theorem Failed.tight (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : BoundedSite A u K R L k i) (hj : BoundedSite A u K R L k j) :
    K^200 * |det2 A u k i j| ≤ K^19 * L^2 := by
  have hR := G.fam.range
  have hg := h.high.trans (hR.climb (by decide : 9 ≤ 12) G.pos.le)
  have h1 := arm_bound hi.comp.2 hj.comp.2 hj.upper hg
  rw [h.sym G] at hg
  have h2 := arm_bound hj.comp.2 hi.comp.2 hi.upper hg
  have hp := G.hp
  refine ((h.det G).trans (max_le h1 h2)).trans ?_
  linarith only [hR.ramp (by decide : 18 < 19) (sq_nonneg L),
    show 0 ≤ K^18 * L^2 by positivity]

theorem Failed.floor (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : BoundedSite A u K R L k i) (hj : BoundedSite A u K R L k j) :
    L ≤ K^31 * |edge A u k i| := by
  have hp := G.hp
  have hL := G.pos
  have hd : 100 * K^18 * |det2 A u k i j| ≤ L^2 := by
    have hg := (mul_le_mul_of_nonneg_right (G.fam.range.absorb (by decide : 37 < 200))
      (abs_nonneg _)).trans (h.tight G hi hj)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K^19)
    linarith only [hg]
  have hg : L^2 ≤ K^18 * (link A u k i j)^2 := by
    have hh := pow_le_pow_left₀ hL.le h.low 2
    rw [mul_pow,sq_abs,← pow_mul] at hh
    exact hh
  have hd' : (link A u k i j)^2 ≤ |edge A u k i| * |edge A u k j| +
      |det2 A u k i j| := by
    have hl := (abs_le.mp (le_refl |det2 A u k i j|)).1
    unfold det2 at hl ⊢
    rw [←abs_mul]
    linarith only [hl,le_abs_self (edge A u k i * edge A u k j)]
  have ht := mul_le_mul_of_nonneg_left
    (hd'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hj.upper (abs_nonneg _)) _))
    (by positivity : 0 ≤ K^18)
  have hq := mul_le_mul_of_nonneg_right (G.fam.range.absorb (by decide : 30 < 31))
    (mul_nonneg (abs_nonneg (edge A u k i)) hL.le)
  apply le_of_mul_le_mul_right _ hL
  linarith only [hq,ht,hg,hd,sq_nonneg L]

end Bernoulli.Pole
