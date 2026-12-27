module

public import Bernoulli.TinyPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting a large set of regular positions with few small edges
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

theorem Peak.seed_of_star (h : Peak A u K R) (H : Family A u K τ) (hk : Regular K u k)
    (hT : T ⊆ pool K u) (hb : 10000 * (τ * sizeR n) < (#T:ℝ))
    (hf : ∀ i ∈ T, ¬Tall A u R k i) : ∃ S, Seed A u K R τ S := by
  obtain ⟨S,hs,hl,hh⟩ := (h.typical_col H hk hT).keep
  have hS := hs.trans hT
  have ha : 8000 * (τ * sizeR n) ≤ (#S:ℝ) := by linarith only [hl,hb,H.range.budget]
  refine ⟨S,hS,ha,?_⟩
  intro i hi
  have hi' := in_pool.mp (hS hi)
  have hne : k ≠ i := by
    intro he
    subst i
    have hx := hh k hi
    rw [col_same,rms_zero,mul_zero] at hx
    exact h.pos.not_ge hx
  have hm := H.sharp_many hk hi' hne hS
  have hc := hm.raise (show 2 * (τ * sizeR n) ≤ (#S:ℝ)/500 by
    linarith only [ha,H.range.budget])
  exact hc.imp fun j hj he =>
    he.force_tall H h.pos hk hi' (in_pool.mp (hS hj)) (hh i hi) (hf i (hs hi)) (hf j (hs hj))

theorem Peak.seed (h : Peak A u K R) (H : Family A u K τ) :
    ∃ S, Seed A u K R τ S := by
  by_cases hall : ∀ k ∈ pool K u, Mostly (10000 * (τ * sizeR n)) (pool K u) (Tall A u R k)
  · exact ⟨_,Subset.refl _,by linarith only [H.dense,H.range.budget],fun i hi =>
      (hall i hi).raise (by linarith only [H.dense,H.range.budget])⟩
  push Not at hall
  obtain ⟨k,hk,hb⟩ := hall
  rw [mostly_iff] at hb
  exact h.seed_of_star H (in_pool.mp hk) (filter_subset _ _) (lt_of_not_ge hb)
    fun _ hi => (mem_filter.mp hi).2

theorem Seed.pos (h : Seed A u K R τ S) (H : Family A u K τ) : 0 < (#S:ℝ) := by
  linarith only [h.large,H.range.budget]

theorem Seed.regular (h : Seed A u K R τ S) (hi : i ∈ S) : Regular K u i :=
  in_pool.mp (h.sub hi)

end Bernoulli.Pole
