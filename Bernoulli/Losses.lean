module

public import Bernoulli.TriangleWorks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining exceptional sets and choosing witnesses
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open scoped Classical
variable {J : Type} {S T : Finset J} {P Q : J → Prop} {a b : ℝ}

def Mostly (b : ℝ) (S : Finset J) (P : J → Prop) : Prop :=
  ∑ i ∈ S, ind (¬ P i) ≤ b

theorem mostly_iff [DecidablePred (fun i => ¬P i)] :
    Mostly b S P ↔ (#(S.filter (fun i => ¬P i)):ℝ) ≤ b := by
  unfold Mostly
  rw [ind_filter]

theorem Mostly.test (h : Mostly b S P) (hs : T ⊆ S) (hp : ∀ i ∈ T, ¬ P i) :
    (#T:ℝ) ≤ b := by
  have hh : T ⊆ S.filter (fun i => ¬ P i) := fun i hi => mem_filter.mpr ⟨hs hi,hp i hi⟩
  exact (Nat.cast_le.mpr (card_le_card hh)).trans (mostly_iff.mp h)

theorem mostly_of_test
    (h : ∀ T ⊆ S, (∀ i ∈ T, ¬ P i) → (#T:ℝ) ≤ b) : Mostly b S P :=
  mostly_iff.mpr (h _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)

theorem Mostly.shrink (h : Mostly b S P) (hs : T ⊆ S) : Mostly b T P :=
  mostly_of_test fun _ ht => h.test (ht.trans hs)

theorem Mostly.raise (h : Mostly b S P) (hb : b ≤ a) : Mostly a S P :=
  le_trans h hb

theorem Mostly.imp (h : Mostly b S P) (hp : ∀ i ∈ S, P i → Q i) : Mostly b S Q :=
  mostly_of_test fun _ ht hn => h.test ht fun i hi hpi => hn i hi (hp i (ht hi) hpi)

theorem Mostly.both (hp : Mostly a S P) (hq : Mostly b S Q) :
    Mostly (a+b) S (fun i => P i ∧ Q i) := by
  refine le_trans ?_ (add_le_add (show ∑ i ∈ S, ind (¬P i) ≤ a from hp)
    (show ∑ i ∈ S, ind (¬Q i) ≤ b from hq))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases g : Q i <;> simp [h,g]

theorem Mostly.pick (h : Mostly b S P) (hs : b < (#S:ℝ)) : ∃ i ∈ S, P i := by
  by_contra! hn
  exact hs.not_ge (h.test (Subset.refl _) hn)

theorem Mostly.keep (h : Mostly b S P) :
    ∃ T ⊆ S, (#S:ℝ) - b ≤ (#T:ℝ) ∧ ∀ i ∈ T, P i := by
  refine ⟨S.filter P, filter_subset _ _, ?_,fun _ hi => (mem_filter.mp hi).2⟩
  have he : (#(S.filter P):ℝ) + (#(S.filter fun i => ¬P i):ℝ) = (#S:ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) P
  linarith only [he,mostly_iff.mp h]

theorem pick_mem (hs : 0 < (#S:ℝ)) : ∃ i, i ∈ S :=
  card_pos.mp (by exact_mod_cast hs)

theorem pick_distinct (hs : 1 < (#S:ℝ)) : ∃ i ∈ S, ∃ j ∈ S, i ≠ j :=
  one_lt_card.mp (by exact_mod_cast hs)

theorem majority (h : ∀ i ∈ S, P i ∨ Q i) :
    ∃ T ⊆ S, (#S:ℝ) / 2 ≤ (#T:ℝ) ∧ ((∀ i ∈ T, P i) ∨ (∀ i ∈ T, Q i)) := by
  by_cases hp : (#S:ℝ) / 2 ≤ (#(S.filter P):ℝ)
  · exact ⟨_,filter_subset _ _,hp,Or.inl fun _ hi => (mem_filter.mp hi).2⟩
  have hh : Mostly ((#S:ℝ)/2) S Q := by
    apply mostly_of_test
    intro U hu hn
    have hu' : U ⊆ S.filter P := fun i hi =>
      mem_filter.mpr ⟨hu hi,(h i (hu hi)).resolve_right (hn i hi)⟩
    exact (Nat.cast_le.mpr (card_le_card hu')).trans (le_of_not_ge hp)
  obtain ⟨T,ht,he,hq⟩ := hh.keep
  exact ⟨T,ht,by linarith only [he],Or.inr hq⟩

end Bernoulli.Pole
