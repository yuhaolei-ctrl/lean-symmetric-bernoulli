module

public import Bernoulli.FailureGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a pivot and a common column magnitude on most of the seed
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

theorem Seed.trim (h : Seed A u K R τ S) (H : Family A u K τ) (ht : Table A u K R)
    (hc : score (K^500) A < (τ * sizeR n)^3) :
    ∃ k L V, V ⊆ S ∧ 9 * (#S:ℝ) / 10 ≤ (#V:ℝ) ∧
      Arena A u K τ R L ((#S:ℝ)/300) k ∧
      ∀ i ∈ V, Stalk A u K R L k i ∧ QuietAt (K^500) (τ * sizeR n) A k i := by
  have hp := H.range.budget
  have hl := h.large
  obtain ⟨k,hk,hq⟩ := (quiet_many hp hc S).pick (by linarith only [hl,hp])
  obtain ⟨T,hts,hlt,hh⟩ := ((h.tall k hk).both (hq.many hp S)).keep
  have hr := h.regular hk
  obtain ⟨L,hL,ha⟩ := H.anchor hr (hts.trans h.sub)
    (fun i hi => (hh i hi).1.ne ht.pos) (by linarith only [hp,hl,hlt])
  obtain ⟨V,hv,hlv,he⟩ := ha.keep
  have hs := hv.trans hts
  refine ⟨k,L,V,hs,by linarith only [hp,hl,hlt,hlv],⟨H,ht,hr,hL,?_,hc⟩,?_⟩
  · linarith only [hp,hl]
  intro i hi
  obtain ⟨ha',hb⟩ := hh i (hv hi)
  exact ⟨⟨h.regular (hs hi),ha',he i hi⟩,hb⟩

theorem Seed.web (h : Seed A u K R τ S) (G : Arena A u K τ R L ((#S:ℝ)/300) k)
    (hs : V ⊆ S)
    (hv : ∀ i ∈ V, Stalk A u K R L k i ∧ QuietAt (K^500) (τ * sizeR n) A k i) :
    Web ((#S:ℝ)/300) V (Failed A u K R L k) := by
  intro i hi
  obtain ⟨ha,hq⟩ := hv i hi
  have hd := (h.tall i (hs hi)).shrink hs
  have he := G.fam.sharp_many G.pivot ha.reg (ha.tall.ne G.tab.pos) (hs.trans h.sub)
  have hm := hd.both ((hq.many V).both he)
  refine (Mostly.imp hm ?_).raise ?_
  · intro j hj hb
    obtain ⟨hd',hw,hsh⟩ := hb
    have hj' := (hv j hj).1
    obtain ⟨h₁,h₂⟩ := ha.comp.control hsh G.hp
    exact ⟨⟨G.pivot,ha.reg,hj'.reg,ha.tall,hj'.tall,hd'⟩,hw,h₁,h₂⟩
  linarith only [h.large,G.fam.range.budget]

theorem Family.web (H : Family A u K τ) (hc : score (K^500) A < (τ * sizeR n)^3) :
    ∃ R L b k S, Arena A u K τ R L b k ∧ 270*b ≤ (#S:ℝ) ∧
      (∀ i ∈ S, Stalk A u K R L k i) ∧ Web b S (Failed A u K R L k) := by
  obtain ⟨R,hr⟩ := H.peak
  obtain ⟨T,ht⟩ := hr.seed H
  obtain ⟨k,L,S,hs,hl,G,hv⟩ := ht.trim H hr.toTable hc
  exact ⟨R,L,_,k,S,G,by linarith only [hl],fun i hi => (hv i hi).1,ht.web G hs hv⟩

end Bernoulli.Pole
