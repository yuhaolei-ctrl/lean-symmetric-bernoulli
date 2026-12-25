module

public import Bernoulli.TranslateRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# How many coordinate patterns can occur?

The number of distinct coordinate functions on a binary subspace is
bounded by the dimension of its real sign vectors. This uses only a
translation and linear independence of the distinct characters.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule Finset Matrix

variable {V I : Type} [AddCommGroup V] [Module F V]

def coordinate (f : V →ₗ[F] (I → F)) (i : I) : V → F := fun v => f v i

theorem sign_inner [Fintype V] (f : V →ₗ[F] (I → F)) (i j : I)
    (hne : coordinate f i ≠ coordinate f j) :
    ∑ v, signs f v i * signs f v j = 0 := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hne
  have neg (a b : F) (h : a ≠ b) : eps a * eps b = -1 := by
    have hi (z : F) : z = 0 ∨ z = 1 := by revert z; decide
    rcases hi a with rfl|rfl <;> rcases hi b with rfl|rfl <;> simp_all [eps]
  let h := fun v => signs f v i * signs f v j
  have hh (v : V) : h (v+w) = -h v := by
    have hx : eps (f w i) * eps (f w j) = -1 := neg _ _ hw
    simp only [h,signs,map_add,Pi.add_apply,eps_add]
    rw [mul_mul_mul_comm,hx,mul_neg_one]
  have he := Equiv.sum_comp (Equiv.addRight w) h
  change ∑ v, h (v+w) = ∑ v, h v at he
  simp_rw [hh] at he
  rw [sum_neg_distrib] at he
  change ∑ v, h v = 0
  linarith

theorem coordinate_count [Finite V] [Fintype I] (f : V →ₗ[F] (I → F)) :
    (Set.range (coordinate f)).ncard ≤ finrank ℝ (span ℝ (Set.range (signs f))) := by
  classical
  let := Fintype.ofFinite V
  let M : Matrix V I ℝ := Matrix.of (signs f)
  let T := Set.range (coordinate f)
  choose a ha using fun t : T => t.property
  have hli : LinearIndependent ℝ (M.col ∘ a) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    let g := fun v => signs f v (a t)
    have he := congrArg (fun x : V → ℝ => x ⬝ᵥ g) hc
    simp only [sum_dotProduct,smul_dotProduct,zero_dotProduct,smul_eq_mul,
      Function.comp_apply] at he
    rw [sum_eq_single t] at he
    · have hs : M.col (a t) ⬝ᵥ g = (Fintype.card V:ℝ) := by
        change ∑ v, eps (f v (a t)) * eps (f v (a t)) = _
        simp
      rw [hs] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)
    · intro j _ hj
      have hn : coordinate f (a j) ≠ coordinate f (a t) := by
        rw [ha,ha]
        exact fun h => hj (Subtype.ext h)
      have hz : M.col (a j) ⬝ᵥ g = 0 := sign_inner f _ _ hn
      rw [hz,mul_zero]
    · exact fun h => (h (mem_univ _)).elim
  change Nat.card T ≤ finrank ℝ (span ℝ (Set.range M.row))
  rw [Nat.card_eq_fintype_card,linearIndependent_iff_card_eq_finrank_span.mp hli,
    ← rank_eq_finrank_span_row,rank_eq_finrank_span_cols]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

theorem coordinate_bound [Finite V] [Fintype I] (f : V →ₗ[F] (I → F))
    {A : Set V} {U : Submodule ℝ (I → ℝ)} (h : ∀ v ∈ A, signs f v ∈ U) :
    (Set.range (coordinate f)).ncard * A.ncard ≤ Nat.card V * finrank ℝ U :=
  (Nat.mul_le_mul_right _ (coordinate_count f)).trans
    (translated_rank A (signs f) U h (signs_shift f))

end Bernoulli.Parity
