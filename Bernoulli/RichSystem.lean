module

public import Bernoulli.AffineSparse

/-!
# Unlikely solutions with many additive coincidences
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι K : Type} [Field K] [Fintype ι] {B : Sample ι}

theorem active_gt_two {v : ι → K} (ht : ¬ TrivialRows B)
    (hv : binary K B *ᵥ v = 0) (hne : v ≠ 0) : 2 < #(active v) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨j,hj,hij⟩ : ∃ j, v j ≠ 0 ∧ i ≠ j := by
    by_contra! he
    have hs : active v ⊆ {i} := fun k hk =>
      mem_singleton.mpr (he k (mem_active.mp hk)).symm
    apply ht
    left
    refine ⟨i,fun k => ?_⟩
    have h := congrFun hv k
    rw [mulVec_active hs, sum_singleton, binary_symm, Pi.zero_apply] at h
    rw [binary_apply] at h
    exact pick_injective (one_ne_zero : (1:K) ≠ 0) ((mul_eq_zero.mp h).resolve_right hi)
  by_contra h
  have hs : active v ⊆ {i,j} := by
    intro k hk
    by_cases hki : i = k
    · simp [hki]
    by_cases hkj : j = k
    · simp [hkj]
    exact (h (two_lt_card.mpr ⟨i,mem_active.mpr hi,j,mem_active.mpr hj,k,hk,hij,hki,hkj⟩)).elim
  apply ht
  right
  refine ⟨i,j,hij,fun k => ?_⟩
  have he := congrFun hv k
  rw [mulVec_active hs, sum_pair hij, binary_symm B k i, binary_symm B k j,
    binary_apply, binary_apply, Pi.zero_apply] at he
  cases e : B s(i,k) <;> cases f : B s(j,k) <;> simp_all only
    [pick_false, pick_true, zero_mul, one_mul, zero_add, add_zero]

theorem active_pos {v : ι → K} (hne : v ≠ 0) : 0 < #(active v) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  exact card_pos.mpr ⟨i,mem_active.mpr hi⟩

variable {q m : ℕ} [Fact q.Prime]

theorem FieldRange.two_ne (h : FieldRange q m) : (2:ZMod q) ≠ 0 := by
  intro he
  have hq : q ≤ 2 := Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using he))
  have h1 := h.1
  have h2 := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ 4*m by omega)).trans h.2.1
  omega

variable [DecidableEq ι]

/-- A nonzero solution for which two random subset sums often agree. -/
def RichSolution (m : ℕ) (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) (A : Sample ι) : Prop :=
  ∃ v ≠ (0 : ι → ZMod q), Rich m v ∧ (binary (ZMod q) A + T) *ᵥ v = z

theorem rich_dense_bound (h : FieldRange q m) (hn : 2 * seedSize m ≤ Fintype.card ι / 128)
    (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) :
    prob (fun A => ∃ v : ι → ZMod q, Fintype.card ι / 128 < #(active v) ∧
      Rich m v ∧ (binary (ZMod q) A + T) *ᵥ v = z) ≤ (1/4:ℝ)^Fintype.card ι := by
  classical
  let V := univ.filter fun v : ι → ZMod q => Fintype.card ι / 128 < #(active v) ∧ Rich m v
  let P := fun v => Equations v (z - T *ᵥ v)
  refine le_trans ?_ ((prob_union_le_sum V P).trans (rich_atom_sum h hn V (fun v => z - T *ᵥ v)
    (fun _ hv => (mem_filter.mp hv).2.2) ?_))
  · apply prob_mono
    rintro A ⟨v,ha,hr,he⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,ha,hr⟩,affine_iff.mp he⟩
  intro v hv S hS
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt hS (mem_filter.mp hv).2.1)
  exact ⟨i,hne,mem_active.mp hi⟩

theorem rich_solution_bound (h : FieldRange q m) (hn : 2 * seedSize m ≤ Fintype.card ι / 128)
    (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) :
    prob (RichSolution m T z) ≤ (3/5:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι := by
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (affine_sparse_all T z) (rich_dense_bound h hn T z)))
  apply prob_mono
  rintro A ⟨v,hv,hr,he⟩
  rcases le_or_gt #(active v) (Fintype.card ι / 128) with ha|ha
  · exact Or.inl ⟨v,he,active_pos hv,ha⟩
  · exact Or.inr ⟨v,ha,hr,he⟩

theorem rich_null_bound (h : FieldRange q m) (hn : 2 * seedSize m ≤ Fintype.card ι / 128) :
    prob (fun A : Sample ι => ¬TrivialRows A ∧ RichSolution m (0 : Matrix ι ι (ZMod q)) 0 A) ≤
      (9/20:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι := by
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (affine_sparse_three h.two_ne 0 0) (rich_dense_bound h hn 0 0)))
  apply prob_mono
  rintro A ⟨ht,v,hv,hr,he⟩
  rcases le_or_gt #(active v) (Fintype.card ι / 128) with ha|ha
  · exact Or.inl ⟨v,he,active_gt_two ht (by simpa using he) hv,ha⟩
  · exact Or.inr ⟨v,ha,hr,he⟩

end Bernoulli
