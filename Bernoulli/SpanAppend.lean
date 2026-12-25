module

public import Bernoulli.SmallKernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Completing a given subspace with a few columns

A strict extension increases the dimension. This lets us choose columns
from a spanning list with a bound in terms of the missing dimension.
-/

@[expose] public section

namespace Bernoulli

open Module Finset

variable {K E ι : Type} [Field K] [AddCommGroup E] [Module K E]

/-- Linear span of a list of vectors indexed by an arbitrary finite type. -/
def colSpace (K : Type) [Field K] {E ι : Type} [AddCommGroup E] [Module K E]
    (x : ι → E) : Submodule K E := Submodule.span K (Set.range x)

/-- Restrict a family to coordinates in a given finite set. -/
def part {Ω : Type} (J : Finset ι) (x : ι → Ω) : J → Ω := fun j => x j.val

theorem colSpace_le {x : ι → E} {V : Submodule K E} :
    colSpace K x ≤ V ↔ ∀ i, x i ∈ V := by
  simp only [colSpace,Submodule.span_le,Set.range_subset_iff,SetLike.mem_coe]

theorem mem_colSpace (x : ι → E) (i : ι) : x i ∈ colSpace K x := colSpace_le.mp le_rfl i

theorem part_colSpace_le {x : ι → E} {J : Finset ι} {V : Submodule K E} :
    colSpace K (part J x) ≤ V ↔ ∀ i ∈ J, x i ∈ V := by
  rw [colSpace_le]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h j => h j.val j.property⟩

theorem colSpace_part (J : Finset ι) (x : ι → E) :
    colSpace K (part J x) ≤ colSpace K x :=
  part_colSpace_le.mpr fun i _ => mem_colSpace x i

theorem colSpace_cons {n : ℕ} (x : Fin n → E) (y : E) :
    colSpace K (Fin.cons y x) = Submodule.span K {y} ⊔ colSpace K x := by
  have h : Set.range (Fin.cons y x : Fin (n+1) → E) = {y} ∪ Set.range x := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases
      · exact Or.inl (by simp)
      · rename_i i
        exact Or.inr ⟨i,by simp⟩
    · rintro (h | ⟨i,rfl⟩)
      · exact ⟨0,by simp [show z = y from h]⟩
      · exact ⟨i.succ,Fin.cons_succ _ _ _⟩
  rw [colSpace,h,Submodule.span_union]
  rfl

variable [FiniteDimensional K E]

theorem complete_by_columns (x : ι → E) (U : Submodule K E) (hu : U ≤ colSpace K x) :
    ∃ J : Finset ι, #J + finrank K U ≤ finrank K (colSpace K x) ∧
      U ⊔ colSpace K (part J x) = colSpace K x := by
  classical
  by_cases he : colSpace K x ≤ U
  · refine ⟨∅,by rw [card_empty,zero_add]; exact Submodule.finrank_mono hu,?_⟩
    exact le_antisymm (sup_le hu (colSpace_part _ _)) (he.trans le_sup_left)
  obtain ⟨i,hi⟩ := not_forall.mp (mt colSpace_le.mpr he)
  let V := U ⊔ Submodule.span K {x i}
  have hv : V ≤ colSpace K x :=
    sup_le hu ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_colSpace x i))
  have hv' : U < V :=
    lt_of_le_not_ge le_sup_left (fun h => hi
      ((Submodule.span_singleton_le_iff_mem _ _).mp (le_sup_right.trans h)))
  have hd := Submodule.finrank_lt_finrank_of_lt hv'
  have hd' := Submodule.finrank_mono hv
  obtain ⟨J,hj,hj'⟩ := complete_by_columns x V hv
  have hs : Submodule.span K {x i} ≤ colSpace K (part (insert i J) x) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_colSpace (part (insert i J) x)
      ⟨i,mem_insert_self _ _⟩)
  have hs' : colSpace K (part J x) ≤ colSpace K (part (insert i J) x) :=
    part_colSpace_le.mpr fun j hj => mem_colSpace (part (insert i J) x)
      ⟨j,mem_insert_of_mem hj⟩
  refine ⟨insert i J,by have := card_insert_le i J; omega,?_⟩
  refine le_antisymm (sup_le hu (colSpace_part _ _)) ?_
  exact hj'.symm.le.trans (sup_le (sup_le_sup_left hs _) (hs'.trans le_sup_right))
termination_by finrank K (colSpace K x) - finrank K U
decreasing_by
  change finrank K (colSpace K x) - finrank K V < finrank K (colSpace K x) - finrank K U
  omega

end Bernoulli
