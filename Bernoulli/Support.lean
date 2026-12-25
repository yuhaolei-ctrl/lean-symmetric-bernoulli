module

public import Bernoulli.Truncation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Encoding a kernel direction on a prescribed support

At most `|s|` rows suffice to determine all equations on vectors supported
on `s`. When these rows are fixed, one representative direction works for
every completion in the same event.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Module

variable {ι : Type} [Fintype ι] {B : Sample ι}

/-- Nonzero coordinates of a real vector. -/
noncomputable def supp (v : ι → ℝ) : Finset ι := by
  classical
  exact univ.filter fun i => v i ≠ 0

@[simp] theorem mem_supp {i : ι} {v : ι → ℝ} : i ∈ supp v ↔ v i ≠ 0 := by
  classical
  simp [supp]

theorem off_supp {v : ι → ℝ} {i : ι} (h : i ∉ supp v) : v i = 0 :=
  Classical.byContradiction fun e => h (mem_supp.mpr e)

theorem mulVec_sum_support {s : Finset ι} {v : ι → ℝ} (hs : supp v ⊆ s) (B : Sample ι) (i : ι) :
    (bits B *ᵥ v) i = ∑ j ∈ s, bits B i j * v j := by
  symm
  exact sum_subset (subset_univ s) fun j _ hj => mul_eq_zero_of_right _
    (off_supp fun he => hj (hs he))

theorem support_gt_two {v : ι → ℝ} (ht : ¬ TrivialRows B)
    (hv : v ∈ nullSpace B) (hne : v ≠ 0) : 2 < #(supp v) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨j,hj,hij⟩ : ∃ j, v j ≠ 0 ∧ i ≠ j := by
    by_contra! he
    have hs : supp v ⊆ {i} := fun k hk =>
      mem_singleton.mpr (he k (mem_supp.mp hk)).symm
    apply ht
    left
    refine ⟨i,fun k => ?_⟩
    have h := congrFun (mem_nullSpace.mp hv) k
    rw [mulVec_sum_support hs, sum_singleton, bits_symm, Pi.zero_apply] at h
    exact bit_injective ((mul_eq_zero.mp h).resolve_right hi)
  by_contra h
  have hs : supp v ⊆ {i,j} := by
    intro k hk
    by_cases hki : i = k
    · simp [hki]
    by_cases hkj : j = k
    · simp [hkj]
    exact (h (two_lt_card.mpr ⟨i,mem_supp.mpr hi,j,mem_supp.mpr hj,k,hk,hij,hki,hkj⟩)).elim
  apply ht
  right
  refine ⟨i,j,hij,fun k => ?_⟩
  have he := congrFun (mem_nullSpace.mp hv) k
  rw [mulVec_sum_support hs, sum_pair hij, bits_symm B k i, bits_symm B k j,
    bits_apply, bits_apply, Pi.zero_apply] at he
  cases e : B s(i,k) <;> cases f : B s(j,k) <;> simp_all only
    [bit_false, bit_true, zero_mul, one_mul, zero_add, add_zero]

/-- Testing these rows suffices for all kernel conditions supported in `s`. -/
def Determines (s J : Finset ι) (B : Sample ι) : Prop :=
  ∀ v : ι → ℝ, supp v ⊆ s → (∀ i ∈ J, (bits B *ᵥ v) i = 0) → v ∈ nullSpace B

theorem exists_determining (B : Sample ι) (s : Finset ι) :
    ∃ J : Finset ι, #J ≤ #s ∧ Determines s J B := by
  classical
  let b : ι → (s → ℝ) := fun i j => bits B i j.val
  obtain ⟨κ,a,ha,hspan,hlin⟩ := exists_linearIndependent' ℝ b
  let := hlin.finite
  let := Fintype.ofFinite κ
  refine ⟨univ.image a,?_,?_⟩
  · have hk := hlin.fintype_card_le_finrank
    rw [finrank_pi, Fintype.card_coe] at hk
    exact card_image_le.trans ((card_univ.le).trans hk)
  intro v hs he
  let f : (s → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => z ⬝ᵥ (fun k : s => v k.val)
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have hf (i : ι) : f (b i) = (bits B *ᵥ v) i := by
    rw [mulVec_sum_support hs]
    exact (sum_subtype s (fun _ => Iff.rfl) (fun k => bits B i k * v k)).symm
  have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker f := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (hf (a k)).trans (he _ (mem_image_of_mem _ (mem_univ k)))
  rw [mem_nullSpace]
  funext i
  rw [← hf]
  exact hle (Submodule.subset_span (Set.mem_range_self i))

/-- A kernel witness with exact support and fixed determining rows. -/
def Witness (s J : Finset ι) (B : Sample ι) : Prop :=
  Determines s J B ∧ ∃ v ∈ nullSpace B, supp v = s

theorem transfer_witness {s J : Finset ι} {A B : Sample ι} {v : ι → ℝ}
    (h : Determines s J B) (he : ∀ i ∈ J, ∀ j ∈ s, B s(i,j) = A s(i,j))
    (hv : v ∈ nullSpace A) (hs : supp v = s) : v ∈ nullSpace B := by
  apply h v hs.subset
  intro i hi
  have e := congrFun (mem_nullSpace.mp hv) i
  rw [mulVec_sum_support hs.subset] at e ⊢
  exact (sum_congr rfl fun j hj => by rw [bits_apply,bits_apply,he i hi j hj]).trans e

end Bernoulli
