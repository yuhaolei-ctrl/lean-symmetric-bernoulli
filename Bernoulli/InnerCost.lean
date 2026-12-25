module

public import Bernoulli.SeedBlock
import Mathlib.Tactic.Positivity

/-!
# Charging the selected coefficients to a joint kernel count

We pad to two disjoint sets of the same size. Only the smaller original
sets are needed for the outside-row estimates. The entire padded square
is available for testing the remaining equations independently.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι : Type} [DecidableEq ι] {I J L R : Finset ι}

abbrev Address (q : ℕ) (I : Finset ι) := (I → ZMod q) × (I → ZMod q)

def seedAddress (q : ℕ) (e : I ≃ J) (v : ι → ℤ) : Address q I :=
  (fun i => (v i.val : ZMod q), fun i => (v (e i).val : ZMod q))

noncomputable def addressCost {q : ℕ} [Fact q.Prime] (p : Address q I) : ℝ :=
  bothCost p.1 p.2

variable [Fintype ι] (q : ℕ) [Fact q.Prime]

theorem inside_probability (e : I ≃ J) (hd : Disjoint I J) (v z : ι → ℤ) (A : Sample ι) :
    prob (fun t => Equations v z (insideFlip e t A)) ≤ addressCost (seedAddress q e v) := by
  let x := fun i : I => v i.val
  let y := fun j : I => v (e j).val
  let a := fun i : I => z i.val - walk v (univ \ J) (row i.val A)
  let b := fun j : I => z (e j).val - walk v (univ \ I) (row (e j).val A)
  refine le_trans ?_ (int_rect_bound q x y a b)
  rw [← prob_equiv (insideRead e A) (Q := fun s =>
    (∀ i, ∑ j, pick (y j) (s (i,j)) = a i) ∧ (∀ j, ∑ i, pick (x i) (s (i,j)) = b j))
    (P := fun t =>
    (∀ i, ∑ j, pick (y j) (insideRead e A t (i,j)) = a i) ∧
      (∀ j, ∑ i, pick (x i) (insideRead e A t (i,j)) = b j)) (fun _ => Iff.rfl)]
  exact prob_mono fun t => inside_equations e hd v z A t

theorem seeded_via {G : Type} [AddCommGroup G] (e : I ≃ J) (hd : Disjoint I J)
    (hl : L ⊆ I) (hr : R ⊆ J) (v z : ι → G) {c : ℝ}
    (hc : 0 ≤ c) (hin : ∀ A, prob (fun t => Equations v z (insideFlip e t A)) ≤ c) :
    prob (Equations v z) ≤
      rowBound v L R ^ #((I ∪ J)ᶜ) * c := by
  let T := (I ∪ J)ᶜ
  have hp : prob (RowsAt T v z) ≤ rowBound v L R ^ #T :=
    prob_rows_at v z (hd.mono hl hr) (disjoint_compl_left.mono_right (union_subset_union hl hr))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hc)
  rw [prob_randomize (Equations v z) (insideFlip e),prob_eq_mean,← mean_mul_const]
  apply mean_mono
  intro A
  by_cases ho : RowsAt T v z A
  · rw [ind_of_true ho,one_mul]
    exact hin A
  · rw [ind_of_false ho,zero_mul]
    exact le_of_eq (prob_of_empty fun t ht => ho (outside_rows e v z A t ht))

theorem seeded_equations (e : I ≃ J) (hd : Disjoint I J)
    (hl : L ⊆ I) (hr : R ⊆ J) (v z : ι → ℤ) :
    prob (Equations v z) ≤
      rowBound v L R ^ #((I ∪ J)ᶜ) * addressCost (seedAddress q e v) :=
  seeded_via e hd hl hr v z (prob_nonneg _) (inside_probability q e hd v z)

theorem pad_disjoint {l : ℕ} (hn : 2*l ≤ Fintype.card ι)
    (hd : Disjoint L R) (hl : #L ≤ l) (hr : #R ≤ l) :
    ∃ I J : Finset ι, L ⊆ I ∧ R ⊆ J ∧ Disjoint I J ∧ #I = l ∧ #J = l := by
  have hlr : L ⊆ Rᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp hd h)
  obtain ⟨I,hi,hi',hi''⟩ := exists_subsuperset_card_eq hlr hl (by rw [card_compl]; omega)
  have hri : R ⊆ Iᶜ := fun _ h => mem_compl.mpr fun h' => mem_compl.mp (hi' h') h
  obtain ⟨J,hj,hj',hj''⟩ := exists_subsuperset_card_eq hri hr (by rw [card_compl]; omega)
  exact ⟨I,J,hi,hj,disjoint_left.mpr (fun _ h h' => mem_compl.mp (hj' h') h),hi'',hj''⟩

end Bernoulli
