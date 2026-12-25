module

public import Bernoulli.CrossBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation on classes with fixed selected entries

On each class, the cardinality of the remaining alphabet times the row
bound is at most 1/1024. The same number of coordinates occurs in the
count of possible words and the probability estimate.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- Values at the positions in a finite set. -/
def record (S : Finset ι) (v : ι → G) (i : S) : G := v i.val

/-- All possible assignments on a specified set, with values in `A`. -/
def words (S : Finset ι) (A : Finset G) : Finset (S → G) :=
  Fintype.piFinset (fun _ : S => A)

omit [Fintype ι] [AddCommGroup G] in
@[simp] theorem card_words (S : Finset ι) (A : Finset G) : #(words S A) = (#A)^#S := by
  simp [words, Fintype.card_piFinset]

omit [Fintype ι] [AddCommGroup G] in
@[simp] theorem mem_words {S : Finset ι} {A : Finset G} {v : ι → G} :
    record S v ∈ words S A ↔ ∀ i ∈ S, v i ∈ A := by
  simp [record,words]

omit [AddCommGroup G] in
/-- A class of words with fixed entries on a set and a common alphabet
on the complement. -/
theorem fiber_size (V : Finset (ι → G)) (S : Finset ι) (A : Finset G)
    (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ S, v i = w i)
    (ha : ∀ v ∈ V, ∀ i ∉ S, v i ∈ A) : #V ≤ (#A)^#(Sᶜ) := by
  rw [← card_words (Sᶜ) A]
  apply card_le_card_of_injOn (record (Sᶜ))
  · exact fun v hv => mem_words.mpr fun i hi => ha v hv i (mem_compl.mp hi)
  · intro v hv w hw h
    funext i
    by_cases hi : i ∈ S
    · exact he v hv w hw i hi
    · exact congrFun h ⟨i,mem_compl.mpr hi⟩

/-- Both selected sets regard each remaining coefficient as an almost period. -/
def Selected (I J : Finset ι) (v : ι → G) : Prop :=
  ∀ i ∉ I ∪ J, Near (walk v I) (v i) ∧ Near (walk v J) (v i)

theorem same_rowBound {v w : ι → G} {I J : Finset ι}
    (h : ∀ i ∈ I ∪ J, v i = w i) : rowBound v I J = rowBound w I J := by
  rw [rowBound,rowBound,walk_congr (I := I) (v := v) (w := w)
    (fun i hi => h i (mem_union_left _ hi)),walk_congr (I := J) (v := v) (w := w)
    (fun i hi => h i (mem_union_right _ hi))]

variable [IsAddTorsionFree G]

theorem fiber_alphabet (V : Finset (ι → G)) (A : Finset G) (hA : (0:G) ∈ A)
    {S I J : Finset ι} (hS : S ⊆ I ∪ J)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ A) (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ I ∪ J, v i = w i)
    (hs : ∀ v ∈ V, ∀ i ∉ I ∪ J, Near (walk v S) (v i))
    {w : ι → G} (hw : w ∈ V) (h0 : ∃ i ∉ I ∪ J, w i ≠ 0) :
    (#V:ℝ) * (collision (walk w S)) ^ #((I ∪ J)ᶜ) ≤ (1/1024:ℝ) ^ #((I ∪ J)ᶜ) := by
  let D := alphabet A (walk w S)
  have hd (v : ι → G) (hv : v ∈ V) (i : ι) (hi : i ∉ I ∪ J) : v i ∈ D := by
    have hf := walk_congr (v := v) (w := w) (I := S) fun j hj => he v hv w hw j (hS hj)
    exact mem_alphabet.mpr ⟨hu v hv i, hf ▸ hs v hv i hi⟩
  obtain ⟨i,hi,hwi⟩ := h0
  have hc : 2 ≤ #D := by
    have hz : (0:G) ∈ D := mem_alphabet.mpr ⟨hA, near_zero _⟩
    by_contra! h
    exact hwi (card_le_one.mp (by omega) _ (hd w hw i hi) _ hz)
  have hv := fiber_size V (I ∪ J) D he hd
  calc
    _ ≤ (#D:ℝ)^#((I ∪ J)ᶜ) * collision (walk w S)^#((I ∪ J)ᶜ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hv)
        (pow_nonneg (collision_nonneg _) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (collision_nonneg _))
        (alphabet_bound (walk w S) A hc) _

theorem fiber_bound (V : Finset (ι → G)) (A : Finset G) (hA : (0:G) ∈ A)
    (z : (ι → G) → ι → G) {I J : Finset ι} (hd : Disjoint I J)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ A) (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ I ∪ J, v i = w i)
    (hs : ∀ v ∈ V, Selected I J v) (h0 : ∀ v ∈ V, ∃ i ∉ I ∪ J, v i ≠ 0) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤ (1/1024:ℝ) ^ #((I ∪ J)ᶜ) := by
  rcases V.eq_empty_or_nonempty with e | ⟨w,hw⟩
  · rw [e,sum_empty]
    positivity
  calc
    _ ≤ ∑ _v ∈ V, (rowBound w I J) ^ #((I ∪ J)ᶜ) := by
      apply sum_le_sum
      intro v hv
      rw [← same_rowBound (I := I) (J := J) (he v hv w hw)]
      exact prob_equations v (z v) hd
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,rowBound]
      rcases le_total (collision (walk w I)) (collision (walk w J)) with h|h
      · rw [max_eq_right h]
        exact fiber_alphabet V A hA subset_union_right hu he
          (fun v hv i hi => (hs v hv i hi).2) hw (h0 w hw)
      · rw [max_eq_left h]
        exact fiber_alphabet V A hA subset_union_left hu he
          (fun v hv i hi => (hs v hv i hi).1) hw (h0 w hw)

end Bernoulli
