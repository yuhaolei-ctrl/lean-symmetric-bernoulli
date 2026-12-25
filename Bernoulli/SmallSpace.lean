module

public import Bernoulli.SmallProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subspaces contracted by the random matrix

The variational definition permits both relabeling and deletion
without choosing a system of eigenvectors.
-/

@[expose] public section

namespace Bernoulli.Bulk

open Module Matrix Sum

variable {I J : Type} [Fintype I] [Fintype J] {T a : ℝ} {r : ℕ}
  {A : Sample I} {u : Unit ⊕ I → Bool}

def Contracts (T : ℝ) (A : Sample I) (V : Space I) : Prop :=
  ∀ v ∈ V, energy (bits A *ᵥ v) ≤ T * energy v

def ManySmall (T : ℝ) (r : ℕ) (A : Sample I) : Prop :=
  ∃ V : Space I, r ≤ finrank ℝ V ∧ Contracts T A V

def Distinguished (T a : ℝ) (r : ℕ) (A : Sample (Unit ⊕ I)) : Prop :=
  ManySmall T (r+1) A ∧ ∃ v : Unit ⊕ I → ℝ,
    energy (bits A *ᵥ v) ≤ T * energy v ∧ energy v = v (inl ()) ∧ a ≤ v (inl ())

omit [Fintype I] [Fintype J] in
def reindexMap (e : J ≃ I) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v := v ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindex_mul (A : Sample I) (e : J ≃ I) (v : I → ℝ) :
    bits (relabel e A) *ᵥ (v ∘ e) = (bits A *ᵥ v) ∘ e := by
  funext i
  exact Equiv.sum_comp e (fun j => bits A (e i) j * v j)

theorem ManySmall.reindex (h : ManySmall T r A) (e : J ≃ I) :
    ManySmall T r (relabel e A) := by
  obtain ⟨V,hr,h⟩ := h
  let W := V.map (reindexMap e)
  refine ⟨W,hr.trans ?_,?_⟩
  · let f : V →ₗ[ℝ] W :=
      { toFun := fun v => ⟨v.val ∘ e,⟨_,v.property,rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro x y he
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun (congrArg (fun w : W => w.val) he) j
  rintro _ ⟨v,hv,rfl⟩
  change energy (bits (relabel e A) *ᵥ (v ∘ e)) ≤ T * energy (v ∘ e)
  rw [reindex_mul,energy_comp,energy_comp]
  exact h v hv

theorem energy_tail (v : Unit ⊕ I → ℝ) : energy (tailVec v) ≤ energy v := by
  rw [energy_split v]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [Fintype I] in
def tailMap : (Unit ⊕ I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun := tailVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ManySmall.delete (h : ManySmall T (r+1) (border A u)) : ManySmall T r A := by
  obtain ⟨V,hr,h⟩ := h
  let U : Space (Unit ⊕ I) := V ⊓ LinearMap.ker (LinearMap.proj (inl ()))
  let W := U.map tailMap
  have hh : r ≤ finrank ℝ U := Nat.le_of_succ_le_succ (hr.trans (cut_rank V _))
  refine ⟨W,hh.trans ?_,?_⟩
  · let f : U →ₗ[ℝ] W :=
      { toFun := fun v => ⟨tailVec v.val,⟨_,v.property,rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro x y he
    have ht : tailVec x.val = tailVec y.val := congrArg (fun w : W => w.val) he
    exact Subtype.ext ((pad_of_head_zero x.property.2).symm.trans
      ((congrArg pad ht).trans (pad_of_head_zero y.property.2)))
  rintro _ ⟨v,hv,rfl⟩
  have hz : v (inl ()) = 0 := hv.2
  have ht := (energy_tail _).trans (h v hv.1)
  rw [tail_mul,hz,zero_smul,zero_add,energy_split v,hz,zero_pow (by decide : 2 ≠ 0),
    zero_add] at ht
  exact ht

end Bernoulli.Bulk
