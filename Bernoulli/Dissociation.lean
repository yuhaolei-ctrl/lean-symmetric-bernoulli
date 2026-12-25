module

public import Bernoulli.LargeTail
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Sparse signed representations from a large atom

A maximal set on which every insertion halves the collision probability
gives a signed representation of every omitted coefficient. The integer
matrix of the representation contains an identity block on the chosen set.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem signed_selection {G : Type} [AddCommGroup G] (v : ι → G) :
    ∃ I : Finset ι, collision (walk v univ) ≤ (1/2:ℝ)^#I ∧
      ∀ i ∉ I, ∃ x y, walk v I x - walk v I y = v i := by
  classical
  let S := (univ : Finset ι).powerset.filter fun I => collision (walk v I) ≤ (1/2:ℝ)^#I
  have he : (∅ : Finset ι) ∈ S := by
    apply mem_filter.mpr
    rw [card_empty,pow_zero]
    exact ⟨mem_powerset.mpr (empty_subset _),collision_le_one _⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image S card ⟨∅,he⟩
  have hc := (mem_filter.mp hI).2
  refine ⟨I,(walk_antitone v (subset_univ I)).trans hc,?_⟩
  intro i hi
  by_contra! hn
  have hz : corr (walk v I) (v i) = 0 := by
    rw [corr_eq_atom]
    exact prob_of_empty fun p => hn p.1 p.2
  have ht : insert i I ∈ S := by
    apply mem_filter.mpr
    rw [card_insert_of_notMem hi,pow_succ,collision_insert v hi,hz]
    exact ⟨mem_powerset.mpr (subset_univ _),by linarith⟩
  have := hmax _ ht
  rw [card_insert_of_notMem hi] at this
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem signed_row {K : Type} [Ring K] {v : ι → K} {I : Finset ι}
    {x y : ι → Bool} {a : K} (h : walk v I x - walk v I y = a) :
    ∃ r : I → ℤ, (∀ j, |r j| ≤ 1) ∧
      (fun j => (r j : K)) ⬝ᵥ (fun j => v j.val) = a := by
  refine ⟨fun j => (if x j then 1 else 0) - (if y j then 1 else 0),?_,?_⟩
  · intro j
    dsimp only
    split <;> split <;> norm_num
  rw [← h,dotProduct,walk,walk,← sum_sub_distrib,← sum_attach I]
  apply sum_congr rfl
  intro j _
  simp only [pick]
  cases x j <;> cases y j <;> simp

theorem signed_representation {K : Type} [Ring K] (v : ι → K) :
    ∃ (I : Finset ι) (R : Matrix ι I ℤ),
      collision (walk v univ) ≤ (1/2:ℝ)^#I ∧
      R.submatrix (fun i : I => i.val) id = 1 ∧ (∀ i j, |R i j| ≤ 1) ∧
      (R.map (Int.castRingHom K)) *ᵥ (fun j => v j.val) = v := by
  obtain ⟨I,hc,hr⟩ := signed_selection v
  have hh (i : ι) : ∃ r : I → ℤ, (∀ j, i ∈ I → r j = if i = j.val then 1 else 0) ∧
      (∀ j, |r j| ≤ 1) ∧ (fun j => (r j : K)) ⬝ᵥ (fun j => v j.val) = v i := by
    by_cases hi : i ∈ I
    · let k : I := ⟨i,hi⟩
      refine ⟨fun j => if i = j.val then 1 else 0,fun _ _ => rfl,
        fun j => by dsimp only; split <;> norm_num,?_⟩
      have he (j : I) : i = j.val ↔ k = j := ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : I => z.val) h⟩
      simp only [dotProduct,he,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,
        one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
      rfl
    obtain ⟨x,y,hxy⟩ := hr i hi
    obtain ⟨r,hb,he⟩ := signed_row hxy
    exact ⟨r,fun _ h => (hi h).elim,hb,he⟩
  choose r he hb hv using hh
  refine ⟨I,Matrix.of r,hc,?_,hb,funext hv⟩
  ext i j
  rw [submatrix_apply,Matrix.of_apply,he _ _ i.property,id,Matrix.one_apply]
  simp only [Subtype.val_inj]

end Bernoulli
