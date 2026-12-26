module

public import Bernoulli.SheetFlag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting maximal lattices by the truncated arithmetic mass
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

open scoped Classical in
noncomputable def catalog (A : Mat I) (s : Finset ℕ) : Finset (Parity.Grid I) :=
  s.biUnion fun h => univ.image (fun H : Family A h => H.val)

theorem catalog_mem {s : Finset ℕ} (f : Fits A (Index H) H) (hm : Index H ∈ s) :
    H ∈ catalog A s := by
  classical
  exact mem_biUnion.mpr ⟨_,hm,mem_image.mpr ⟨⟨_,f⟩,mem_univ _,rfl⟩⟩

theorem catalog_bound (A : Mat I) (s : Finset ℕ) :
    (#(catalog A s):ℝ) ≤ ∑ h ∈ s, count A h := by
  classical
  simp only [count,← Nat.cast_sum]
  exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans
    (le_of_eq card_univ)))

structure Good (P M : ℕ) (A : Mat I) : Prop where
  symm : Aᵀ = A
  inv : A.det ≠ 0
  control : Controlled P A
  cutoff : ∃ K, 1 < K ∧ K*P ≤ M ∧ K ≤ M ∧ ¬LargeIndex K M A

namespace Good

variable (g : Good P M A)
include g

theorem data (hl : Complete A L) :
    ∃ H, Fits A (Index H) H ∧ Index H ∈ Icc 1 M ∧ Records P L H := by
  obtain ⟨K,hk,hp,hle,hno⟩ := g.cutoff
  exact hl.records g.symm g.inv hk hp hle hno

theorem encode {X : Type} (f : X → Set (I → ℝ)) (hi : Function.Injective f)
    (hf : ∀ x, Complete A (f x)) (s : Finset ℕ)
    (hs : ∀ x H, Records P (f x) H → Index H ∈ Icc 1 M → Index H ∈ s) :
    Nonempty (X ↪ catalog A s) := by
  choose G hG hm hR using fun x => g.data (hf x)
  let d : X → catalog A s := fun x => ⟨G x,catalog_mem (hG x) (hs x _ (hR x) (hm x))⟩
  refine ⟨⟨d,?_⟩⟩
  intro x y h
  have he : G x = G y := congrArg (fun z : catalog A s => z.val) h
  exact hi (g.control.separate (hf x) (hf y) (hR x) (he.symm ▸ hR y))

theorem finite : Finite {L // Complete A L} := by
  obtain ⟨e⟩ := g.encode (fun x : {L // Complete A L} => x.val) Subtype.val_injective
    (fun x => x.property) (Icc 1 M) (fun _ _ _ h => h)
  exact Finite.of_injective _ e.injective

theorem flagged (hp : p.Prime) (hle : p ≤ P) :
    (Nat.card {L // Complete A L ∧ Flag p L}:ℝ) ≤ marked p M A := by
  let X := {L // Complete A L ∧ Flag p L}
  obtain ⟨e⟩ := g.encode (fun x : X => x.val) Subtype.val_injective
    (fun x => x.property.1) ((Icc 1 M).filter (p ∣ ·))
    (fun x _ h hm => mem_filter.mpr ⟨hm,x.property.2.record hp hle h⟩)
  refine le_trans ?_ (catalog_bound A _)
  have he := Nat.card_le_card_of_injective _ e.injective
  rw [Nat.card_eq_fintype_card (α := catalog A _),Fintype.card_coe] at he
  exact Nat.cast_le.mpr he

end Good

end Bernoulli.Frame
