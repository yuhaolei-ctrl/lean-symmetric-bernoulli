module

public import Bernoulli.PivotMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting sets and squared mass to the complement of the pivot
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}

noncomputable def restrictSet (k : Pos n) (S : Finset (Pos n)) :=
  univ.filter fun i : Fin (n+2) => k.succAbove i ∈ S

theorem restrict_in (l : Fin (n+2)) : l ∈ restrictSet k S ↔ k.succAbove l ∈ S := by
  simp [restrictSet]

theorem restrict_subset (k : Pos n) (S : Finset (Pos n)) :
    (restrictSet k S).image k.succAbove ⊆ S := by
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  exact (restrict_in l).mp hl

theorem restrict_covers (k : Pos n) (S : Finset (Pos n)) :
    S ⊆ insert k ((restrictSet k S).image k.succAbove) := by
  intro i hi
  obtain ⟨l,rfl⟩ := (moveFirst k).surjective i
  rcases l with ⟨⟨⟩⟩|l
  · rw [moveFirst_inl]; exact mem_insert_self _ _
  rw [moveFirst_inr] at hi ⊢
  exact mem_insert_of_mem (mem_image_of_mem _ ((restrict_in l).mpr hi))

theorem restrict_size (k : Pos n) (S : Finset (Pos n)) :
    #(restrictSet k S) ≤ #S ∧ #S ≤ #(restrictSet k S) + 1 := by
  have ht : #((restrictSet k S).image k.succAbove) = #(restrictSet k S) :=
    card_image_of_injective _ (fun _ _ h => Fin.succAbove_right_injective h)
  have h1 := card_le_card (restrict_subset k S)
  have h2 := (card_le_card (restrict_covers k S)).trans (card_insert_le _ _)
  rw [ht] at h1 h2
  exact ⟨h1,h2⟩

theorem restrict_mass (k : Pos n) (S : Finset (Pos n)) (v : Full n) :
    mass (restrictSet k S) (omitAt k v) ≤ mass S v := by
  refine le_trans ?_ (mass_mono (restrict_subset k S) v)
  rw [mass,mass,sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
  exact le_of_eq (sum_congr rfl fun l _ => by rw [omit_entry])

def Local (A : Sample (Pos n)) (k : Pos n) (v : Full n) :=
  v k = 0 ∧ Few (minor A k) (omitAt k v)

theorem local_of (hk : v k = 0) (hi : ∀ r : Pos n, r ≠ k → r ≠ i → r ≠ j →
    (bits A *ᵥ v) r = 0) : Local A k v := by
  refine ⟨hk,restrictSet k {i,j},(restrict_size _ _).1.trans ?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  intro l hl
  rw [← omit_image _ hk,omit_entry]
  rw [restrict_in,mem_insert,mem_singleton,not_or] at hl
  exact hi _ (Fin.succAbove_ne _ _) hl.1 hl.2

end Bernoulli.Pole
