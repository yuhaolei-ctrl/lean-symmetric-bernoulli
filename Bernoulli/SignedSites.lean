module

public import Bernoulli.DiagonalFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a common diagonal sign and a two-sided diagonal scale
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

structure Site (A : Sample (Pos n)) (u : Full n) (K R L θ : ℝ) (k i : Pos n) : Prop
    extends BoundedSite A u K R L k i where
  lower : L ≤ K^31 * |edge A u k i|
  phase : Phase θ
  diag : edge A u k i = θ * |edge A u k i|

theorem Arena.signed_sites (G : Arena A u K τ R L b k)
    (hs : 270*b ≤ (#S:ℝ)) (hv : ∀ i ∈ S, Stalk A u K R L k i)
    (hw : Web b S (Failed A u K R L k)) :
    ∃ θ T, 120*b ≤ (#T:ℝ) ∧ (∀ i ∈ T, Site A u K R L θ k i) ∧
      Web b T (Failed A u K R L k) := by
  obtain ⟨V,hv',hl,hd⟩ := (G.small_diags hv hw).keep
  have hg (i) (hi : i ∈ V) : BoundedSite A u K R L k i :=
    ⟨hv i (hv' hi),hd i hi⟩
  have hw' := hw.shrink hv'
  have he (i) (hi : i ∈ V) : L ≤ K^31 * |edge A u k i| := by
    obtain ⟨j,hj,h⟩ := (hw' i hi).pick (by linarith only [hl,hs,G.bpos])
    exact h.floor G (hg i hi) (hg j hj)
  obtain ⟨T,ht,hlt,θ,hθ,hq⟩ := same_phase (S := V)
    (D := fun i t => edge A u k i = t * |edge A u k i|) (fun i _ => phase_of _)
  exact ⟨θ,T,by linarith only [hlt,hl,hs,G.bpos],
    fun i hi => ⟨hg i (ht hi),he i (ht hi),hθ,hq i hi⟩,hw'.shrink ht⟩

theorem Family.signed_sites (H : Family A u K τ) (hc : score (K^500) A < (τ * sizeR n)^3) :
    ∃ R L b k θ S, Arena A u K τ R L b k ∧ 120*b ≤ (#S:ℝ) ∧
      (∀ i ∈ S, Site A u K R L θ k i) ∧ Web b S (Failed A u K R L k) := by
  obtain ⟨R,L,b,k,V,G,hs,hv,hw⟩ := H.web hc
  obtain ⟨θ,S,hh⟩ := G.signed_sites hs hv hw
  exact ⟨R,L,b,k,θ,S,G,hh⟩

theorem Site.pos (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    0 < |edge A u k i| := pos_of_mul_pos_right (G.pos.trans_le hi.lower)
      (pow_nonneg G.hp.le _)

theorem Site.ne (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    u i ≠ 0 := hi.reg.ne G.hp

theorem Site.off (hi : Site A u K R L θ k i) (G : Arena A u K τ R L b k) :
    i ≠ k := (hi.tall.ne G.tab.pos).symm

end Bernoulli.Pole
