module

public import Bernoulli.Interlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic images and the multiplicity of the first coordinate
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {K U : AddSubgroup G} {d e j : ℕ}
variable [Finite G]
variable {C : Type} [AddCommGroup C] [IsAddCyclic C] [Finite C]
    [Finite H] {M : AddSubgroup H}

omit [Finite C] in
theorem cyclic_bound (U : AddSubgroup C) (hd : 0 < d) (hu : ∀ x ∈ U, d • x = 0) :
    Nat.card U ≤ d := by
  apply Nat.le_of_dvd hd
  rw [← IsAddCyclic.exponent_eq_card]
  exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => Subtype.ext (hu _ x.property)

def firstMap (M : AddSubgroup H) (f : H →+ C) (d : ℕ) : cut M d →+ C :=
  f.comp (cut M d).subtype

noncomputable def heads (M : AddSubgroup H) (f : H →+ C) (d : ℕ) :=
  Nat.card (firstMap M f d).range

omit [Finite H] in
theorem heads_ratio (M : AddSubgroup H) (f : H →+ C) (hd : 0 < d) (he : e ∣ d) :
    heads M f d * e ≤ heads M f e * d := by
  obtain ⟨k,rfl⟩ := he
  have hk : 0 < k := Nat.pos_of_mul_pos_left hd
  let A := (firstMap M f (e*k)).range
  let B := (firstMap M f e).range
  have hs : (times A k).range ≤ B := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := x.property
    have hy : k • z.val ∈ cut M e :=
      ⟨M.nsmul_mem z.property.1 k,by rw [← mul_smul]; exact z.property.2⟩
    refine ⟨⟨_,hy⟩,?_⟩
    change f (k • z.val) = k • x.val
    rw [map_nsmul]
    exact congrArg (fun s => k • s) hz
  have hl : num A k ≤ k := cyclic_bound (cut A k) hk (fun _ h => h.2)
  have ht : Nat.card A ≤ k * Nat.card B :=
    (times_card A k).symm.le.trans (Nat.mul_le_mul hl (AddSubgroup.card_le_of_le hs))
  exact (Nat.mul_le_mul_right e ht).trans_eq (by unfold B heads; ring)

def CyclicStep (K : AddSubgroup G) (M : AddSubgroup H) (U : AddSubgroup G) (f : H →+ C) :=
  U ≤ K ∧ ∀ d, num M d = num U d * heads M f d

omit [Finite H] in
theorem CyclicStep.interlaces {f : H →+ C} (h : CyclicStep K M U f) : Interlaces K M := by
  intro d e hd he
  have hl := Nat.mul_le_mul (num_compare h.1 he) (heads_ratio M f hd he)
  rw [h.2 d,h.2 e]
  linarith only [hl]

omit [Finite G] [Finite H] [Finite C] in
theorem CyclicStep.count {f : H →+ C} (h : CyclicStep K M U f)
    {k o : ℕ} (hk : 0 < k) (hko : d = k*o)
    (hu : num U d * o ≤ num K d)
    (hr : ∀ z ∈ cut M d, k • f z = 0) :
    num M d * d ≤ num K d * k^2 := by
  have ht : heads M f d ≤ k := by
    apply cyclic_bound _ hk
    rintro _ ⟨v,rfl⟩
    exact hr _ v.property
  rw [h.2 d]
  calc
    _ ≤ num U d * k * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ ht)
    _ = num U d * o * k^2 := by rw [hko]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu

end Bernoulli.Profile
