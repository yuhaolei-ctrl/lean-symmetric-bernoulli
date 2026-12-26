module

public import Bernoulli.FormCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal sets with integral mutual pairings
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

def Mutual (A : Mat I) (L : Set (I → ℝ)) := ∀ x ∈ L, ∀ y ∈ L, Whole (form A x y)

structure Complete (A : Mat I) (L : Set (I → ℝ)) : Prop where
  std : ∀ z, realVec z ∈ L
  integral : Mutual A L
  maximal : ∀ x, Whole (form A x x) → (∀ y ∈ L, Whole (form A x y)) → x ∈ L

omit [DecidableEq I] in
theorem complete_exists (hs : Aᵀ = A) (hu : Mutual A U) (hz : ∀ z, realVec z ∈ U) :
    ∃ L, U ⊆ L ∧ Complete A L := by
  let S := {C | Mutual A C}
  have hc : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcm hch _
    refine ⟨⋃₀ c,?_,fun s h => Set.subset_sUnion_of_mem h⟩
    intro x hx y hy
    obtain ⟨C,hC,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨D,hD,hy⟩ := Set.mem_sUnion.mp hy
    obtain ⟨E,hE,he,hf⟩ := hch.directedOn C hC D hD
    exact hcm hE x (he hx) y (hf hy)
  obtain ⟨L,hL,hl,hm⟩ := zorn_subset_nonempty S hc U hu
  refine ⟨L,hL,fun z => hL (hz z),hl,?_⟩
  intro x hx he
  have ht : insert x L ∈ S := by
    intro y hy z hz'
    rcases Set.mem_insert_iff.mp hy with rfl|hyl <;>
      rcases Set.mem_insert_iff.mp hz' with rfl|hzl
    · exact hx
    · exact he _ hzl
    · rw [form_symm hs]; exact he _ hyl
    exact hl _ hyl _ hzl
  exact hm ht (Set.subset_insert _ _) (Set.mem_insert _ _)

omit [DecidableEq I] in
theorem contains_one (hs : Aᵀ = A) (hx : Whole (form A x x))
    (hi : ∃ v, over A *ᵥ x = realVec v) : ∃ L, Complete A L ∧ x ∈ L := by
  obtain ⟨v,hv⟩ := hi
  let U := insert x (Set.range (realVec (ι := I)))
  have hu : Mutual A U := by
    intro y hy z hz
    rcases Set.mem_insert_iff.mp hy with rfl|⟨a,rfl⟩ <;>
      rcases Set.mem_insert_iff.mp hz with rfl|⟨b,rfl⟩
    · exact hx
    · rw [form_symm hs,form,hv]; exact dot_int _ _
    · rw [form,hv]; exact dot_int _ _
    exact form_std _ _ _
  obtain ⟨L,hL,hl⟩ := complete_exists hs hu (fun z => Set.mem_insert_of_mem _ (Set.mem_range_self z))
  exact ⟨L,hl,hL (Set.mem_insert _ _)⟩

omit [DecidableEq I] in
theorem Complete.extends (f : Complete A L) (g : Complete A U)
    (h : ∀ x ∈ L, ∀ y ∈ U, Whole (form A x y)) : L ⊆ U :=
  fun x hx => g.maximal x (f.integral _ hx _ hx) (h _ hx)

end Bernoulli.Frame
