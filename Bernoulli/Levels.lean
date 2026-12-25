module

public import Bernoulli.SmallKernel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing finite nonnegative functions by their upper levels

Signed masses are convenient here. Subtracting the smallest positive
value from all positive entries is a finite version of layer cake.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι : Type} [Fintype ι]

theorem level_nonneg (f w : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∑ i, w i * ind (t ≤ f i)) :
    0 ≤ ∑ i, w i * f i := by
  classical
  by_cases he : (univ.filter (fun i => 0 < f i)).Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image _ f he
    have hpos := (mem_filter.mp hj).2
    let g := fun i => max (f i - f j) 0
    have hg (i) : 0 ≤ g i := le_max_right _ _
    have hg' (t : ℝ) (ht : 0 < t) : 0 ≤ ∑ i, w i * ind (t ≤ g i) := by
      have e (i) : (t ≤ g i) = (t + f j ≤ f i) := by
        simp only [g,le_max_iff,not_le.mpr ht,or_false,le_sub_iff_add_le]
      simp_rw [e]
      exact h _ (add_pos ht hpos)
    have hlt : #(univ.filter (fun i => 0 < g i)) < #(univ.filter (fun i => 0 < f i)) := by
      apply card_lt_card
      refine ⟨?_,?_⟩
      · intro i hi
        have hp := (mem_filter.mp hi).2
        simp only [g,lt_max_iff,lt_self_iff_false,or_false] at hp
        exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
      · intro hs
        have hp := (mem_filter.mp (hs hj)).2
        simp [g] at hp
    have hrec := level_nonneg g w hg hg'
    have e (i) : w i * f i = w i * g i + w i * ind (f j ≤ f i) * f j := by
      by_cases hi : 0 < f i
      · have hle := hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
        rw [ind_of_true hle,show g i = f i - f j from max_eq_left (sub_nonneg.mpr hle)]
        ring
      · have hzero := le_antisymm (not_lt.mp hi) (hf i)
        simp [g,hzero,not_le.mpr hpos,max_eq_right (neg_nonpos.mpr hpos.le)]
    simp_rw [e]
    rw [sum_add_distrib,← sum_mul]
    exact add_nonneg hrec (mul_nonneg (h _ hpos) hpos.le)
  · apply sum_nonneg
    intro i _
    have hi : ¬ 0 < f i := fun hi => he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [le_antisymm (not_lt.mp hi) (hf i),mul_zero]
termination_by #(univ.filter (fun i => 0 < f i))
decreasing_by exact hlt

theorem levels_compare (a b c u v : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ t : ℝ, 0 < t →
      (∑ i, u i * ind (t ≤ a i)) + (∑ i, v i * ind (t ≤ b i)) ≤
        2 * ∑ i, ind (t ≤ c i)) :
    (∑ i, u i * a i) + (∑ i, v i * b i) ≤ 2 * ∑ i, c i := by
  let f : ι ⊕ ι ⊕ ι → ℝ := Sum.elim a (Sum.elim b c)
  let w : ι ⊕ ι ⊕ ι → ℝ := Sum.elim (fun i => -u i) (Sum.elim (fun i => -v i) (fun _ => 2))
  have hf : ∀ i, 0 ≤ f i := by
    rintro (i | i | i)
    · exact ha i
    · exact hb i
    · exact hc i
  have hw (t : ℝ) (ht : 0 < t) : 0 ≤ ∑ i, w i * ind (t ≤ f i) := by
    simp only [Fintype.sum_sum_type,w,f,Sum.elim_inl,Sum.elim_inr,neg_mul,
      sum_neg_distrib,← mul_sum]
    linarith only [h t ht]
  have hl := level_nonneg f w hf hw
  simp only [Fintype.sum_sum_type,w,f,Sum.elim_inl,Sum.elim_inr,neg_mul,
    sum_neg_distrib,← mul_sum] at hl
  linarith only [hl]

end Bernoulli
