module

public import Bernoulli.ParitySlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing a spread affine slice
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I V : Type} [Finite I] [Nonempty I] [AddCommGroup V] [Module F V] [Finite V]

theorem spread_slice (v : I → V) {ρ : ℝ} (hr : 0 ≤ ρ) :
    ∃ (S : Set I) (a : S),
      totalLog I ≤ sizeLog S + ρ * totalLog (directions v Set.univ) ∧
      Spread (Set.range (shift v a)) ρ 1 := by
  classical
  let score := fun A : Set I => sizeLog A - ρ * totalLog (directions v A)
  let T := {A : Set I | A.Nonempty}
  have ht : Set.univ ∈ T := Set.univ_nonempty
  obtain ⟨S,hs,hmax⟩ := Set.exists_max_image T score (Set.toFinite T) ⟨_,ht⟩
  obtain ⟨j,hj⟩ := hs
  let a : S := ⟨j,hj⟩
  refine ⟨S,a,?_,?_⟩
  · have he := hmax _ ht
    have hh : sizeLog (Set.univ : Set I) = totalLog I := by
      rw [sizeLog,Set.ncard_univ,totalLog]
    unfold score at he
    rw [hh] at he
    linarith only [he,mul_nonneg hr (totalLog_nonneg (directions v S))]
  intro W _ _ _ f hf
  have : Nonempty S := ⟨a⟩
  obtain ⟨U,hu,he,hl⟩ := log_fiber (f ∘ shift v a)
  have hc : (Subtype.val '' U : Set I) ∈ T := hu.image _
  have hm := hmax _ hc
  have hd := mul_le_mul_of_nonneg_left (fiber_log_drop (a := a) hf he) hr
  have hi : sizeLog (Subtype.val '' U : Set I) = sizeLog U := by
    rw [sizeLog,Set.ncard_image_of_injective U Subtype.val_injective,sizeLog]
  unfold score at hm
  rw [hi] at hm
  rw [Set.range_comp] at hl
  change sizeLog S ≤ _ at hl
  linarith only [hd,hl,hm]

theorem binary_total (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    totalLog V = (finrank F V:ℝ) * Real.log 2 := by
  have he : Nat.card V = 2 ^ finrank F V := by
    rw [Nat.card_congr (finBasis F V).equivFun.toEquiv,Nat.card_fun,
      Nat.card_eq_fintype_card (α := F),Nat.card_fin]
    simp [F,ZMod.card]
  rw [totalLog,he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

omit [Nonempty I] [Finite I] in
theorem directions_log (v : I → V) (S : Set I) {n : ℕ}
    (h : finrank F (span F (Set.range v)) ≤ n) : totalLog (directions v S) ≤ (n:ℝ) := by
  have hh : directions v S ≤ span F (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,j,_,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i,rfl⟩) (Submodule.subset_span ⟨j,rfl⟩)
  rw [binary_total]
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_).trans
    (Nat.cast_le.mpr ((Submodule.finrank_mono hh).trans h))
  exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)

end Bernoulli.Parity
