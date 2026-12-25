module

public import Bernoulli.ParityFill
public import Mathlib.Algebra.Algebra.Operations

/-!
# Dimension bounds for spaces of pointwise products
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule
open scoped Pointwise

variable {I : Type} [Fintype I]

theorem small_generators (U : Submodule ℝ (I → ℝ)) :
    ∃ u : Fin (finrank ℝ U) → I → ℝ, span ℝ (Set.range u) = U := by
  let b := finBasis ℝ U
  refine ⟨U.subtype ∘ b,?_⟩
  rw [Set.range_comp,← map_span,b.span_eq,map_subtype_top]

theorem space_mul_dim (U V : Submodule ℝ (I → ℝ)) :
    finrank ℝ ↥(U*V) ≤ finrank ℝ U * finrank ℝ V := by
  obtain ⟨u,hu⟩ := small_generators U
  obtain ⟨v,hv⟩ := small_generators V
  let w := fun ij : Fin (finrank ℝ U) × Fin (finrank ℝ V) => u ij.1 * v ij.2
  have he : U*V ≤ span ℝ (Set.range w) := by
    conv => lhs; rw [← hu,← hv,span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  refine (Submodule.finrank_mono he).trans ((finrank_range_le_card w).trans_eq ?_)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

omit [Fintype I] in
theorem space_one_dim : finrank ℝ ↥(1 : Submodule ℝ (I → ℝ)) ≤ 1 := by
  rw [Submodule.one_eq_span]
  exact (finrank_span_le_ncard _ (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

theorem space_pow_dim (U : Submodule ℝ (I → ℝ)) (m : ℕ) :
    finrank ℝ ↥(U^m) ≤ (finrank ℝ U)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact space_one_dim
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact (space_mul_dim _ _).trans (Nat.mul_le_mul_right _ ih)

theorem space_sup_one_dim (U : Submodule ℝ (I → ℝ)) :
    finrank ℝ ↥(U ⊔ 1) ≤ finrank ℝ U + 1 := by
  exact le_trans (Nat.le.intro (finrank_sup_add_finrank_inf_eq U 1))
    (Nat.add_le_add_left space_one_dim _)

omit [Fintype I] in
theorem prod_mem_space {J : Type} (U : Submodule ℝ (I → ℝ))
    (s : Finset J) (f : J → I → ℝ) (h : ∀ j ∈ s, f j ∈ U) :
    ∏ j ∈ s, f j ∈ U^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.card_empty,pow_zero]; exact Submodule.one_le.mp le_rfl
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,pow_succ']
    exact Submodule.mul_mem_mul (h _ (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Bernoulli.Parity
