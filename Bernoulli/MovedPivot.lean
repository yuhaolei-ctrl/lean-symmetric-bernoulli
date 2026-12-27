module

public import Bernoulli.PatchTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling columns and edge sizes after moving the pivot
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

theorem Failed.new_edge (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j) :
    |edge A u i j| ≤ K^13 * L := by
  have hR := G.fam.range
  have he := G.fam.edge_size G.pivot_ne (hi.ne G) (hj.ne G)
  have hg := h.high.trans (hR.climb (by decide : 9 ≤ 12) G.pos.le)
  linarith only [he,hg,hi.upper,hj.upper,hR.ramp (by decide : 12 < 13) G.pos.le,
    abs_nonneg (edge A u k i)]

theorem Failed.new_col (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j) :
    rms (col A u i j) ≤ K^13 * L := by
  have hR := G.fam.range
  rw [G.fam.rebase G.pivot_ne (hi.ne G) (hj.ne G)]
  apply (rms_add _ _).trans
  rw [rms_smul,G.fam.unit,mul_one]
  apply (add_le_add (rms_sub _ _) (abs_sub _ _)).trans
  have hg := h.high.trans (hR.climb (by decide : 9 ≤ 12) G.pos.le)
  have hc := hR.climb (by decide : 6 ≤ 12) G.pos.le
  linarith only [hg,hi.upper,hi.comp.2,hj.comp.2,hc,hR.ramp (by decide : 12 < 13) G.pos.le,
    abs_nonneg (edge A u k i)]

theorem Facet.new_link (h : Facet A u K R L θ σ k i j r) (G : Arena A u K τ R L b k) :
    |link A u i j r| ≤ K^14 * L := by
  have ha := abs_le.mp (h.ij.new_edge G h.si h.sj)
  have hb := abs_le.mp (h.ir.new_edge G h.si h.sr)
  have hc := abs_le.mp (h.jr.new_edge G h.sj h.sr)
  have he := G.fam.edge_eq (h.si.ne G) (h.sj.ne G) (h.sr.ne G)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,he,G.fam.range.ramp (by decide : 13 < 14) G.pos.le]

theorem Facet.small_det (h : Facet A u K R L θ σ k i j r) (G : Arena A u K τ R L b k) :
    K^200 * |det2 A u i j r| ≤ K^28 * L^2 := by
  have he := G.fam.range.climb (by decide : 13 ≤ 14) G.pos.le
  have hi := h.ij.new_col G h.si h.sj
  have hj := h.ir.new_col G h.si h.sr
  have hg := h.new_link G
  have h1 := arm_bound hi hj ((h.ir.new_edge G h.si h.sr).trans he) hg
  rw [G.fam.link_symm (h.si.ne G) (h.sj.ne G) (h.sr.ne G)] at hg
  have h2 := arm_bound hj hi ((h.ij.new_edge G h.si h.sj).trans he) hg
  have hp := G.hp
  refine ((h.det G).trans (max_le h1 h2)).trans ?_
  linarith only [G.fam.range.ramp (by decide : 27 < 28) (sq_nonneg L),
    show 0 ≤ K^27 * L^2 by positivity]

end Bernoulli.Pole
