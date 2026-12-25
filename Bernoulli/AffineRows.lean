module

public import Bernoulli.ModScalar
import Mathlib.Tactic.Ring

/-!
# Sparse affine solutions with a fixed matrix shift

For a consistent affine system, a set of determining rows for its
homogeneous part is also a set of determining rows for the system.
The shift can be arbitrary.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Module

section
variable {K ι : Type} [Ring K]

/-- The uniform zero-one matrix, interpreted over a ring. -/
def binary (K : Type) [Ring K] {ι : Type} (A : Sample ι) : Matrix ι ι K :=
  Matrix.of fun i j => pick 1 (A s(i,j))

@[simp] theorem binary_apply (A : Sample ι) (i j : ι) :
    binary K A i j = pick 1 (A s(i,j)) := rfl

theorem binary_symm (A : Sample ι) (i j : ι) :
    binary K A i j = binary K A j i := by rw [binary_apply,binary_apply,Sym2.eq_swap]

variable [Fintype ι]

/-- Coordinates of a vector that are nonzero, over any ring. -/
noncomputable def active (v : ι → K) : Finset ι := by
  classical
  exact univ.filter fun i => v i ≠ 0

@[simp] theorem mem_active {v : ι → K} {i : ι} : i ∈ active v ↔ v i ≠ 0 := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ i))

theorem binary_mulVec (A : Sample ι) (v : ι → K) (i : ι) :
    (binary K A *ᵥ v) i = walk v univ (row i A) := by
  apply sum_congr rfl
  intro j _
  change pick 1 (A s(i,j)) * v j = pick (v j) (A s(i,j))
  cases A s(i,j) <;> simp

theorem affine_iff {T : Matrix ι ι K} {A : Sample ι} {v z : ι → K} :
    (binary K A + T) *ᵥ v = z ↔ Equations v (z - T *ᵥ v) A := by
  rw [add_mulVec,← eq_sub_iff_add_eq,funext_iff]
  simp only [Equations,binary_mulVec]

theorem mulVec_active {s : Finset ι} {v : ι → K} (hv : active v ⊆ s)
    (B : Matrix ι ι K) (i : ι) : (B *ᵥ v) i = ∑ j ∈ s, B i j * v j := by
  symm
  exact sum_subset (subset_univ _) fun j _ hj => by
    rw [show v j = 0 by by_contra h; exact hj (hv (mem_active.mpr h)),mul_zero]

end

variable {K ι : Type} [Field K] [Fintype ι]

def AffineDetermines (s J : Finset ι) (B : Matrix ι ι K) (z : ι → K) : Prop :=
  ∀ v : ι → K, active v ⊆ s → (∀ i ∈ J, (B *ᵥ v) i = z i) → B *ᵥ v = z

theorem determining_zero (B : Matrix ι ι K) (s : Finset ι) :
    ∃ J : Finset ι, #J ≤ #s ∧ AffineDetermines s J B 0 := by
  classical
  let b : ι → (s → K) := fun i j => B i j.val
  obtain ⟨κ,a,_,hspan,hlin⟩ := exists_linearIndependent' K b
  let := hlin.finite
  let := Fintype.ofFinite κ
  refine ⟨univ.image a,?_,?_⟩
  · have hk := hlin.fintype_card_le_finrank
    rw [finrank_pi,Fintype.card_coe] at hk
    exact card_image_le.trans ((card_univ.le).trans hk)
  intro v hs he
  let f : (s → K) →ₗ[K] K :=
    { toFun := fun u => u ⬝ᵥ (fun j : s => v j.val)
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have hf (i : ι) : f (b i) = (B *ᵥ v) i := by
    rw [mulVec_active hs]
    exact (sum_subtype s (fun _ => Iff.rfl) (fun j => B i j * v j)).symm
  have hle : Submodule.span K (Set.range b) ≤ LinearMap.ker f := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (hf (a k)).trans (he _ (mem_image_of_mem _ (mem_univ k)))
  funext i
  rw [← hf]
  exact hle (Submodule.subset_span (Set.mem_range_self i))

theorem determining_affine {B : Matrix ι ι K} {s : Finset ι} {v z : ι → K}
    (hs : active v = s) (hv : B *ᵥ v = z) :
    ∃ J : Finset ι, #J ≤ #s ∧ AffineDetermines s J B z := by
  obtain ⟨J,hJ,h⟩ := determining_zero B s
  refine ⟨J,hJ,?_⟩
  intro w hw he
  have ht : active (w-v) ⊆ s := by
    intro i hi
    by_contra hnot
    have h1 : w i = 0 := by by_contra hh; exact hnot (hw (mem_active.mpr hh))
    have h2 : v i = 0 := by by_contra hh; exact hnot (hs ▸ mem_active.mpr hh)
    exact mem_active.mp hi (by simp [h1,h2])
  have he' (i : ι) (hi : i ∈ J) : (B *ᵥ (w-v)) i = 0 := by
    rw [mulVec_sub,Pi.sub_apply,he i hi,hv,sub_self]
  have hz := h _ ht he'
  rwa [mulVec_sub,hv,sub_eq_zero] at hz

def AffineWitness (s J : Finset ι) (T : Matrix ι ι K) (z : ι → K) (A : Sample ι) : Prop :=
  AffineDetermines s J (binary K A + T) z ∧
    ∃ v : ι → K, (binary K A + T) *ᵥ v = z ∧ active v = s

theorem affine_transfer {s J : Finset ι} {T : Matrix ι ι K} {z v : ι → K} {A B : Sample ι}
    (hd : AffineDetermines s J (binary K B + T) z)
    (he : ∀ i ∈ J, ∀ j ∈ s, B s(i,j) = A s(i,j))
    (hv : (binary K A + T) *ᵥ v = z) (hs : active v = s) :
    (binary K B + T) *ᵥ v = z := by
  apply hd v hs.subset
  intro i hi
  have h := congrFun hv i
  rw [mulVec_active hs.subset] at h ⊢
  exact (sum_congr rfl fun j hj => by simp [he i hi j hj]).trans h

end Bernoulli
