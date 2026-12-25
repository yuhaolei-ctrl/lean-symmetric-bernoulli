module

public import Bernoulli.LatticeParity
import Mathlib.Tactic.Linarith

/-!
# Bounded representatives for elementary binary quotients

A spanning family suffices. Every quotient element is a sum of at
most the quotient dimension many of the images of the generators.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule Finset

variable {I J W : Type} [AddCommGroup W] [Module F W] [Finite W]
  {K : ℕ} {x : J → I → ℤ} {S : Set J}

theorem short_rep (hx : ∀ j i, |x j i| ≤ (K:ℤ)) (a : S)
    (g : lattice x S →+ W) (hg : Function.Surjective g) (y : W) :
    ∃ v : lattice x S, g v = y ∧ ∀ i, |v.val i| ≤ (finrank F W:ℤ) * (2*K) := by
  classical
  let L := lattice x S
  let A := Set.range (g ∘ diffPoint x a)
  have hs : span F A = ⊤ := image_spans x a g hg
  obtain ⟨c,hc,ht,he⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp
    (show y ∈ span F A by rw [hs]; trivial)
  rw [hs,finrank_top] at hc
  let v := Function.surjInv hg
  have hv (z : W) : g (v z) = z := Function.surjInv_eq hg z
  let w : W → L := fun z => if h : z ∈ A then diffPoint x a (Exists.choose h) else v z
  have hw (z : W) : g (w z) = z := by
    by_cases h : z ∈ A
    · rw [show w z = _ from dite_eq_left h]
      exact Exists.choose_spec h
    · rw [show w z = _ from dite_eq_right h,hv]
  have h1 (z : W) (hz : z ∈ c.support) (i : I) : |(w z).val i| ≤ 2*(K:ℤ) := by
    have h := ht hz
    rw [show w z = _ from dite_eq_left h]
    change |x (Exists.choose h).val i - x a.val i| ≤ _
    rw [abs_le]
    have := abs_le.mp (hx (Exists.choose h).val i)
    have := abs_le.mp (hx a.val i)
    omega
  have hc1 (z : W) (hz : z ∈ c.support) : c z = 1 := by
    have h : ∀ u : F, u ≠ 0 → u = 1 := by decide
    exact h _ (Finsupp.mem_support_iff.mp hz)
  refine ⟨∑ z ∈ c.support, w z,?_,?_⟩
  · rw [map_sum,← he]
    unfold Finsupp.sum
    exact Finset.sum_congr rfl fun z hz => by simp only [hw,hc1 z hz,one_smul]
  intro i
  rw [Submodule.coe_sum,Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun z hz => h1 z hz i)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

variable [Fintype I]

omit [Finite W] in
theorem quotient_dim {L : Grid I} (f : Residue L →ₗ[F] W) (hf : Function.Surjective f) :
    finrank F W ≤ Fintype.card I := by
  have ht := LinearMap.finrank_le_finrank_of_surjective hf
  rw [residue_dim] at ht
  exact ht.trans (grid_le _)

end Bernoulli.Parity
