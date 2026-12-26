module

public import Bernoulli.FitProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting grids with bounded index
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Sum

variable {L : Parity.Grid (Unit ⊕ I)}

variable {E : Mat (Unit ⊕ I)} {a x : I → ℤ} {d : ℤ}

abbrev Family (A : Mat I) (m : ℕ) := {G // Fits A m G}

theorem Fits.recognize (f : Fits A m G) (v : I → ℤ) :
    reduceVec m v ∈ reduceVec m '' (G : Set (I → ℤ)) ↔ v ∈ G := by
  refine ⟨?_,fun h => ⟨v,h,rfl⟩⟩
  rintro ⟨w,hw,he⟩
  obtain ⟨u,hu⟩ := congruence he.symm
  rw [hu,← f.index]
  exact G.add_mem hw (annihilate f.full.finite_index u)

instance familyFinite : Finite (Family A m) := by
  by_cases hm : 0 < m
  · let : NeZero m := ⟨hm.ne'⟩
    refine Finite.of_injective (fun G : Family A m => reduceVec m '' (G.val : Set (I → ℤ))) ?_
    intro G H he
    apply Subtype.ext
    ext v
    rw [← G.property.recognize,← H.property.recognize]
    exact iff_of_eq (congrArg (fun s => reduceVec m v ∈ s) he)
  have : IsEmpty (Family A m) := ⟨fun G => hm (Fits.pos G.property)⟩
  infer_instance

noncomputable instance familyFintype : Fintype (Family A m) := Fintype.ofFinite _

noncomputable def count (A : Mat I) (m : ℕ) : ℝ := Fintype.card (Family A m)

theorem count_pos : 0 ≤ count A m := Nat.cast_nonneg _

noncomputable def lifts (C : Chart A h) (t : ℕ) (x : I → ℤ) (d : ℤ) :
    Finset (Parity.Grid (Unit ⊕ I)) := by
  classical
  by_cases ht : t = 0
  · exact ∅
  letI : NeZero t := ⟨ht⟩
  exact (univ.filter (fun a : I → ZMod t => C.Pass t (rep a) x d)).image
    (fun a => grid (triangle C.R (rep a) t))

noncomputable def layers (A : Mat I) (h t : ℕ) (x : I → ℤ) (d : ℤ) :=
  ∑ G : Family A h, ((lifts G.property.chart t x d).card : ℝ)

theorem layers_pos : 0 ≤ layers A h t x d := sum_nonneg fun _ _ => Nat.cast_nonneg _

end Bernoulli.Frame
