module

public import Bernoulli.RoughStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Most coordinates cannot belong to a small prescribed set

The values in the set can be arbitrary residues. The exceptional
coordinates need not be known in advance.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {q m : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def outliers (D : Finset (ZMod q)) (v : ι → ZMod q) : Finset ι :=
  univ.filter fun i => v i ∉ D

def Listed (D : Finset (ZMod q)) (v : ι → ZMod q) :=
  16 * #(outliers D v) ≤ Fintype.card ι

noncomputable def listWeight (D : Finset (ZMod q)) (x : ZMod q) : ℝ :=
  if x ∈ D then 1 else (1/2:ℝ)^16

theorem listWeight_control (D : Finset (ZMod q)) (hd : 16384 * #D ≤ q) :
    ∑ x, listWeight D x ≤ (q:ℝ)/8192 := by
  have he : (#D:ℝ) * 16384 ≤ (q:ℝ) := by exact_mod_cast (by omega : #D * 16384 ≤ q)
  have h1 (x : ZMod q) : listWeight D x ≤ ind (x ∈ D) + 1/65536 := by
    by_cases h : x ∈ D <;> norm_num [listWeight,h]
  refine (sum_le_sum (fun i _ => h1 i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have h : ∑ x, ind (x ∈ D) = (#D:ℝ) := by rw [sum_ind,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [h]
  linarith only [he,Nat.cast_nonneg (α := ℝ) q]

theorem listed_controlled (D : Finset (ZMod q)) (hd : 16384 * #D ≤ q)
    (V : Finset (ι → ZMod q)) (hv : ∀ v ∈ V, Listed D v) : Controlled V := by
  apply controlled_product (listWeight D) (fun x => by unfold listWeight; split <;> norm_num)
    (fun x => by unfold listWeight; split <;> norm_num) (listWeight_control D hd)
  intro v h
  have he (i : ι) : listWeight D (v i) = if v i ∉ D then (1/2:ℝ)^16 else 1 := by
    simp [listWeight]
  simp_rw [he]
  rw [← prod_filter,prod_const,← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hv _ h)

theorem listed_dense_bound (h : FieldRange q m) (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (D : Finset (ZMod q)) (hd : 16384 * #D ≤ q) :
    prob (fun A => ∃ v : ι → ZMod q, Fintype.card ι / 128 < #(active v) ∧
      Listed D v ∧ binary (ZMod q) A *ᵥ v = 0) ≤ (1/4:ℝ)^Fintype.card ι := by
  classical
  let V := univ.filter fun v : ι → ZMod q => Fintype.card ι / 128 < #(active v) ∧ Listed D v
  refine le_trans ?_ ((prob_union_le_sum V (fun v => Equations v 0)).trans
    (controlled_atom_sum h hn V (fun _ => 0)
      (listed_controlled D hd V (fun _ hv => (mem_filter.mp hv).2.2)) ?_))
  · apply prob_mono
    rintro A ⟨v,ha,hr,he⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,ha,hr⟩,fun i => by rw [← binary_mulVec,he]⟩
  intro v hv S hS
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt hS (mem_filter.mp hv).2.1)
  exact ⟨i,hne,mem_active.mp hi⟩

theorem listed_null_bound (h : FieldRange q m) (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (D : Finset (ZMod q)) (hd : 16384 * #D ≤ q) :
    prob (fun A : Sample ι => ¬TrivialRows A ∧ ∃ v : ι → ZMod q,
      v ≠ 0 ∧ Listed D v ∧ binary (ZMod q) A *ᵥ v = 0) ≤
      (9/20:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι := by
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (affine_sparse_three h.two_ne 0 0) (listed_dense_bound h hn D hd)))
  apply prob_mono
  rintro A ⟨ht,v,hv,hr,he⟩
  rcases le_or_gt #(active v) (Fintype.card ι / 128) with ha|ha
  · exact Or.inl ⟨v,by simpa using he,active_gt_two ht he hv,ha⟩
  · exact Or.inr ⟨v,ha,hr,he⟩

end Bernoulli
