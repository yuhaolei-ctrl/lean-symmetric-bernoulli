module

public import Bernoulli.PositivePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a triangle whose test still fails after moving the pivot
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

structure Facet (A : Sample (Pos n)) (u : Full n) (K R L θ σ : ℝ)
    (k i j r : Pos n) : Prop where
  si : Site A u K R L θ k i
  sj : Site A u K R L θ k j
  sr : Site A u K R L θ k r
  ij : Tinted A u K R L θ σ k i j
  ir : Tinted A u K R L θ σ k i r
  jr : Tinted A u K R L θ σ k j r
  miss : ¬ Works (K^500) A i j r

theorem Patch.facet (P : Patch A u K R L b θ σ k S) (G : Arena A u K τ R L b k) :
    ∃ i j r, Facet A u K R L θ σ k i j r := by
  have hp := G.fam.range.budget
  have hl : 6*b < (#S:ℝ) := by linarith only [P.large,G.bpos]
  have h0 := G.budget
  obtain ⟨i,hi,hq⟩ := (quiet_many hp G.small S).pick (by linarith only [hl,h0,hp])
  obtain ⟨j,hj,hij,hq'⟩ := ((P.web i hi).both (hq.many hp S)).pick
    (by linarith only [hl,h0,hp])
  obtain ⟨r,hr,hir,hjr,hw⟩ :=
    ((P.web i hi).both ((P.web j hj).both (hq'.many S))).pick (by linarith only [hl,h0,hp])
  exact ⟨i,j,r,P.site i hi,P.site j hj,P.site r hr,hij,hir,hjr,hw⟩

theorem Facet.triangle (h : Facet A u K R L θ σ k i j r) :
    Triangle A u K R i j r :=
  ⟨h.si.reg,h.sj.reg,h.sr.reg,h.ij.tri.ij,h.ir.tri.ij,h.jr.tri.ij⟩

theorem Facet.det (h : Facet A u K R L θ σ k i j r) (G : Arena A u K τ R L b k) :
    K^200 * |det2 A u i j r| ≤ max (rms (arm A u i j r)) (rms (arm A u i r j)) :=
  h.triangle.failure G.fam G.tab h.miss

end Bernoulli.Pole
