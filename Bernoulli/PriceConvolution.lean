module

public import Bernoulli.GridPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A divisor sum for the mean number of extensions
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

theorem price_count (he : Eligible A M k) (hm : m ≤ M) (c : I → ℤ) (d : ℤ) :
    mean (fun x => mean (fun b => count (augment A (wordVec ℤ x + c) (pick 1 b + d)) m)) ≤
      ∑ e ∈ m.divisorsAntidiagonal, count A e.1 * ((1+error k)/((e.1:ℝ)*e.2^2)) := by
  refine (mean_mono (fun x => mean_mono (fun b => count_rec A (wordVec ℤ x+c)
    (pick 1 b+d) m))).trans ?_
  simp_rw [Cube.mean_finset]
  apply sum_le_sum
  intro e h
  obtain ⟨ha,hb,_,_,eq⟩ := diag_bounds h
  let : NeZero e.1 := ⟨ha.ne'⟩
  let : NeZero e.2 := ⟨hb.ne'⟩
  exact price_layers he (eq.trans_le hm) c d

theorem diag_sum (M : ℕ) (F : ℕ → ℕ → ℝ) (hf : ∀ h t, 1 ≤ h → 1 ≤ t → 0 ≤ F h t) :
    ∑ m ∈ Icc 1 M, ∑ e ∈ m.divisorsAntidiagonal, F e.1 e.2 ≤
      ∑ h ∈ Icc 1 M, ∑ t ∈ Icc 1 M, F h t := by
  have hd : Set.PairwiseDisjoint (Icc 1 M : Finset ℕ) Nat.divisorsAntidiagonal := by
    intro m _ n _ hmn
    refine disjoint_left.mpr fun e h₁ h₂ => hmn ?_
    exact (diag_bounds h₁).2.2.2.2.symm.trans (diag_bounds h₂).2.2.2.2
  have hs : (Icc 1 M).biUnion Nat.divisorsAntidiagonal ⊆ (Icc 1 M) ×ˢ (Icc 1 M) := by
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    obtain ⟨ha₁,ha₂,h₁,h₂,_⟩ := diag_bounds he
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha₁,h₁.trans (mem_Icc.mp ha).2⟩,
      mem_Icc.mpr ⟨ha₂,h₂.trans (mem_Icc.mp ha).2⟩⟩
  rw [← sum_biUnion hd,← sum_product']
  refine sum_le_sum_of_subset_of_nonneg hs fun e he _ =>
    hf _ _ (mem_Icc.mp (mem_product.mp he).1).1 (mem_Icc.mp (mem_product.mp he).2).1

end Bernoulli.Frame
