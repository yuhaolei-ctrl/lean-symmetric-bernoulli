module

public import Bernoulli.LabelTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform choice of all the coefficients after the basis rows are fixed
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D J : Type} [Fintype J] {X : I → J → ℤ} {v : I → D → ZMod q}
    {T K S : Finset I} {B A : Sample I} {b : ℝ}
variable [DecidableEq I] {z : I → D → ℤ}

omit [NeZero q] in
theorem block_test (ht : Tested v S b) (hT : Disjoint T S) (A : Sample I) :
    prob (fun t => RowsAt T v 0 (flipBlock T S ∅ t A)) ≤ b^ #T := by
  let target := fun i : T => -walk v (univ \ S) (row i.val A)
  let P := fun (i : T) (p : WordPair I) => walk v S p.1 = target i
  calc
    _ ≤ prob (fun t => ∀ i, P i (shiftRows T A t i)) := by
      apply prob_mono
      intro t h i
      have he := h _ i.property
      rw [flipBlock_walk (I := S) (J := ∅) (disjoint_empty_right S) (by simpa using hT) v A t i,
        union_empty,Pi.zero_apply,show walk v ∅ (shiftRows T A t i).2 = 0 by simp [walk],
        add_zero] at he
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
    _ = prob (fun p : T → WordPair I => ∀ i, P i (p i)) :=
      prob_equiv (shiftRows T A) (fun _ => Iff.rfl)
    _ ≤ _ := by
      have h (i : T) : prob (P i) ≤ b := (prob_fst (Ω' := I → Bool) (fun x => walk v S x = target i)).le.trans (ht (target i))
      rw [prob_pi P]
      simpa using prod_le_prod₀ (s := (univ : Finset T)) (fun i _ => prob_nonneg (P i))
        (fun i _ => h i)

theorem test_after_record (hb : 0 ≤ b) (hT : Disjoint T S) (hk : K ⊆ T)
    (A : Sample I) (X : I → J → ℤ) (z : I → D → ℤ) :
    prob (fun t => Labeled X T K S b q z (flipBlock (T \ K) S ∅ t A)) ≤ b^ #(T \ K) := by
  by_cases he : ∃ t, Labeled X T K S b q z (flipBlock (T \ K) S ∅ t A)
  · obtain ⟨u,hu⟩ := he
    obtain ⟨v,hv,hr⟩ := uniform_rows hu
    refine le_trans (prob_mono ?_) (block_test hv (hT.mono_left sdiff_subset) A)
    intro t ht
    have hh (i : I) (hi : i ∈ K) :
        row i (flipBlock (T \ K) S ∅ t A) = row i (flipBlock (T \ K) S ∅ u A) := by
      have hi' : i ∉ T \ K := fun h => (mem_sdiff.mp h).2 hi
      have hi'' := disjoint_left.mp hT (hk hi)
      rw [fixed_row hi' hi'',fixed_row hi' hi'']
    exact fun i hi => hr _ ht hh i (mem_sdiff.mp hi).1
  rw [prob_of_empty (fun t h => he ⟨t,h⟩)]
  positivity

theorem labeled_step {P : Sample I → Prop} {H : Finset I} (hp : Uses P H)
    (hH : Disjoint H (T ∪ S)) (hb : 0 ≤ b) (hT : Disjoint T S) (hk : K ⊆ T)
    (X : I → J → ℤ) (z : I → D → ℤ) :
    prob (fun A => P A ∧ Labeled X T K S b q z A) ≤ prob P * b^ #(T \ K) := by
  rw [prob_randomize _ (flipBlock (T \ K) S ∅),prob_eq_mean P,← mean_mul_const]
  apply mean_mono
  intro A
  by_cases he : P A
  · rw [ind_of_true he,one_mul]
    exact (prob_mono (fun _ h => h.2)).trans (test_after_record hb hT hk A X z)
  rw [ind_of_false he,zero_mul]
  apply le_of_eq
  apply prob_of_empty
  rintro t ⟨ht,_⟩
  refine he (hp A _ ?_ ht)
  intro i hi
  have hm := disjoint_left.mp hH hi
  simp only [mem_union,not_or] at hm
  exact fixed_row (fun h => hm.1 (mem_sdiff.mp h).1) hm.2 _ _

end Bernoulli.Spectrum
