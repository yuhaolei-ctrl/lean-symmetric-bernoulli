module

public import Bernoulli.OppositeTones
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large subset with an almost constant relative sign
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

structure Tinted (A : Sample (Pos n)) (u : Full n) (K R L θ σ : ℝ) (k i j : Pos n) : Prop
    extends Failed A u K R L k i j where
  sign : tone A u θ k i j = σ

structure Patch (A : Sample (Pos n)) (u : Full n) (K R L b θ σ : ℝ) (k : Pos n)
    (S : Finset (Pos n)) : Prop where
  large : 25*b ≤ (#S:ℝ)
  site : ∀ i ∈ S, Site A u K R L θ k i
  web : Web (2*b) S (Tinted A u K R L θ σ k)

theorem Arena.single_tone (G : Arena A u K τ R L b k) (hs : 60*b ≤ (#S:ℝ))
    (hv : ∀ i ∈ S, Site A u K R L θ k i) (hw : Web b S (Failed A u K R L k))
    (h : CloseRays A u K L k S) :
    ∃ σ T, Phase σ ∧ Patch A u K R L b θ σ k T := by
  obtain ⟨i,hi⟩ := pick_mem (show 0 < (#S:ℝ) by linarith only [hs,G.bpos])
  obtain ⟨V,hv',hl,he⟩ := (hw i hi).keep
  obtain ⟨T,ht,hg,σ,hσ,hq⟩ := same_phase (S := V)
    (D := fun r s => tone A u θ k i r = s) (fun r _ =>
      ⟨_,tone_phase (hv i hi).phase A u k i r,rfl⟩)
  have hts := ht.trans hv'
  refine ⟨σ,T,hσ,by linarith only [hs,hl,hg,G.bpos],fun j hj => hv j (hts hj),?_⟩
  intro j hj
  have hh := ((hw j (hts hj)).both (h.same G hv (hts hj) hi)).shrink hts
  rw [two_mul]
  exact hh.imp fun r hr h' => ⟨h'.1,(h'.2 h'.1 (he r (ht hr))).trans (hq r hr)⟩

theorem Family.patch (H : Family A u K τ) (hc : score (K^500) A < (τ * sizeR n)^3) :
    ∃ R L b k θ σ S, Arena A u K τ R L b k ∧ Phase σ ∧ Patch A u K R L b θ σ k S := by
  obtain ⟨R,L,b,k,θ,V,G,hs,hv,hw⟩ := H.signed_sites hc
  obtain ⟨T,ht,hl,h⟩ := G.close hs hv hw
  obtain ⟨σ,S,hσ,hh⟩ := G.single_tone hl (fun i hi => hv i (ht hi)) (hw.shrink ht) h
  exact ⟨R,L,b,k,θ,σ,S,G,hσ,hh⟩

theorem Patch.pair (P : Patch A u K R L b θ σ k S) (G : Arena A u K τ R L b k) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j :=
  pick_distinct (by linarith only [P.large,G.plenty])

end Bernoulli.Pole
