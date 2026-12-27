module

public import Bernoulli.AreaError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The negative sign gives squared sums with controlled errors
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

noncomputable def idealEdge (θ x y : ℝ) := θ*(x+y)^2

theorem Site.ideal_bound (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) :
    |idealEdge θ (rootD A u k i) (rootD A u k j)| ≤ K^13 * L := by
  rw [idealEdge,abs_mul,hi.phase.abs,one_mul,abs_of_nonneg (sq_nonneg _)]
  have he := add_le_add (hi.root_upper G) (hj.root_upper G)
  have hh := pow_le_pow_left₀ (add_nonneg (rootD_nn _ _ _ _) (rootD_nn _ _ _ _)) he 2
  rw [←two_mul,mul_pow,mul_pow,sq_sqrt G.pos.le] at hh
  have hp := G.hp
  have hl := G.pos
  linarith only [hh,G.fam.range.ramp (by decide : 12 < 13) hl.le,
    show 0 ≤ K^12 * L by positivity]

theorem Tinted.perturb (h : Tinted A u K R L θ (-1) k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j) :
    Perturb (K^140) (K^13*L) (2*L) (edge A u i j)
      (idealEdge θ (rootD A u k i) (rootD A u k j)) := by
  refine ⟨h.new_edge G hi hj,hi.ideal_bound hj G,?_⟩
  have he : edge A u i j - idealEdge θ (rootD A u k i) (rootD A u k j) =
      -(2 * misfit A u θ (-1) k i j) := by
    rw [G.fam.edge_eq G.pivot_ne (hi.ne G) (hj.ne G),hi.diagonal,hj.diagonal,idealEdge,misfit]
    ring
  rw [he,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h.fit_coarse G hi hj h.sign]

theorem Facet.area_eq (h : Facet A u K R L θ σ k i j r) (G : Arena A u K τ R L b k) :
    areaDet (edge A u i j) (edge A u i r) (edge A u j r) = det2 A u i j r := by
  rw [areaDet,halfThree,G.fam.edge_eq (h.si.ne G) (h.sj.ne G) (h.sr.ne G),det2]
  ring

theorem area_ideal (hθ : Phase θ) (x y z : ℝ) :
    areaDet (idealEdge θ x y) (idealEdge θ x z) (idealEdge θ y z) =
      4*x*y*z*(x+y+z) := by
  calc
    _ = θ^2 * (4*x*y*z*(x+y+z)) := by unfold areaDet halfThree idealEdge; ring
    _ = _ := by rw [hθ.square,one_mul]

end Bernoulli.Pole
