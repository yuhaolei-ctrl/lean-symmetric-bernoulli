module

public import Bernoulli.IdealEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ideal area dominates both the perturbation and the failed determinant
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
variable {P : Patch A u K R L b θ σ k S}
variable {F : Facet A u K R L θ σ k i j r}

theorem ideal_floor (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : √L ≤ K^16 * a) (hy : √L ≤ K^16 * b) (hz : √L ≤ K^16 * c) :
    L^2 ≤ K^64 * (4*a*b*c*(a+b+c)) := by
  have ht : √L ≤ K^16 * (a+b+c) := hx.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hb,hc]) (by positivity))
  have h1 := mul_le_mul hx hy (sqrt_nonneg L) (by positivity)
  have h2 := mul_le_mul hz ht (sqrt_nonneg L) (by positivity)
  rw [←sq,sq_sqrt hL.le] at h1 h2
  have h3 := mul_le_mul h1 h2 hL.le (by positivity)
  linarith only [h3,sq_nonneg L]

theorem Range.area_separation (hR : Range n K τ) (hL : 0 < L)
    (hl : L^2 ≤ K^64 * a) (he : K^140 * |d-a| ≤ 10 * (K^13*L) * (2*L))
    (hd : K^200 * |d| ≤ K^28 * L^2) : False := by
  have hp := hR.pos
  have hu : 100 * K^64 * |d| ≤ L^2 := by
    have hh := (mul_le_mul_of_nonneg_right (hR.absorb (by decide : 92 < 200))
      (abs_nonneg _)).trans hd
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K^28)
    linarith only [hh]
  have hv : 100 * K^64 * |d-a| ≤ 20 * L^2 := by
    have hh := (mul_le_mul_of_nonneg_right (hR.absorb (by decide : 77 < 140))
      (abs_nonneg _)).trans he
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K^13)
    linarith only [hh]
  have hh : a ≤ |d| + |d-a| := by linarith only [le_abs_self d,neg_le_abs (d-a)]
  linarith only [hl,hu,hv,mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le 64),sq_pos_of_pos hL]

theorem Facet.negative_impossible (h : Facet A u K R L θ (-1) k i j r)
    (G : Arena A u K τ R L b k) : False := by
  have he := (h.ij.perturb G h.si h.sj).area (h.ir.perturb G h.si h.sr)
    (h.jr.perturb G h.sj h.sr) (by positivity)
  rw [h.area_eq G,area_ideal h.si.phase] at he
  have hl := ideal_floor G.pos (h.si.root_pos G) (h.sj.root_pos G) (h.sr.root_pos G)
    (h.si.root_lower G) (h.sj.root_lower G) (h.sr.root_lower G)
  exact G.fam.range.area_separation G.pos hl he (h.small_det G)

theorem Patch.negative_impossible (P : Patch A u K R L b θ (-1) k S)
    (G : Arena A u K τ R L b k) : False := by
  obtain ⟨i,j,r,h⟩ := P.facet G
  exact h.negative_impossible G

end Bernoulli.Pole
