module

public import Bernoulli.ParityInterpolate

/-!
# A dimension comparison by averaging translates

A family of sign vectors indexed by a binary vector space is stable
under coordinatewise signs after translating the indices. A basis of
the full family therefore cannot meet a translate of the selected set
in more than the dimension allowed on that set.
-/

@[expose] public section

namespace Bernoulli.Parity

open Finset Module Submodule

variable {V I : Type} [AddCommGroup V] [Finite V] [Fintype I]

theorem translate_card (A : Set V) {J : Type} [Fintype J] (f : J → V) {d : ℕ}
    (h : ∀ g : V, Nat.card {j // f j + g ∈ A} ≤ d) :
    Fintype.card J * A.ncard ≤ Nat.card V * d := by
  classical
  let := Fintype.ofFinite V
  let b := fun (j : J) (g : V) => if f j + g ∈ A then 1 else 0
  have h1 (j : J) : ∑ g, b j g = A.ncard := by
    change (∑ g, if Equiv.addLeft (f j) g ∈ A then 1 else 0) = _
    rw [Equiv.sum_comp (Equiv.addLeft (f j)) (fun v => if v ∈ A then (1:ℕ) else 0)]
    simp [Set.ncard,Set.encard_eq_coe_toFinset_card]
  have h2 (g : V) : ∑ j, b j g ≤ d := by
    have he := h g
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at he
    simpa [b] using he
  have h3 := sum_le_sum (s := univ) fun g _ => h2 g
  rw [sum_comm] at h3
  simpa only [h1,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using h3

theorem translated_rank (A : Set V) (f : V → I → ℝ) (U : Submodule ℝ (I → ℝ))
    (hf : ∀ v ∈ A, f v ∈ U) (ht : ∀ v w, f v = f w * f (v+w)) :
    finrank ℝ (span ℝ (Set.range f)) * A.ncard ≤ Nat.card V * finrank ℝ U := by
  classical
  obtain ⟨J,a,_,ha,hi⟩ := exists_linearIndependent' ℝ f
  let := hi.finite
  let := Fintype.ofFinite J
  rw [← ha]
  have he : Fintype.card J = finrank ℝ (span ℝ (Set.range (f ∘ a))) :=
    linearIndependent_iff_card_eq_finrank_span.mp hi
  rw [← he]
  apply translate_card A a
  intro g
  let T := {j // a j + g ∈ A}
  let L := LinearMap.mulLeft ℝ (f g)
  have hli := hi.comp (fun j : T => j.val) Subtype.val_injective
  have hh : span ℝ (Set.range ((f ∘ a) ∘ (fun j : T => j.val))) ≤ U.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_,hf _ j.property,(ht (a j.val) g).symm⟩
  rw [Nat.card_eq_fintype_card,linearIndependent_iff_card_eq_finrank_span.mp hli]
  exact (Submodule.finrank_mono hh).trans (Submodule.finrank_map_le _ _)

variable [Module F V]

def signs (f : V →ₗ[F] (I → F)) (v : V) : I → ℝ := fun i => eps (f v i)

omit [Finite V] [Fintype I] in
theorem signs_shift (f : V →ₗ[F] (I → F)) (v w : V) :
    signs f v = signs f w * signs f (v+w) := by
  funext i
  simp only [signs,map_add,Pi.add_apply,eps_add,Pi.mul_apply]
  rw [mul_left_comm,eps_mul,mul_one]

end Bernoulli.Parity
