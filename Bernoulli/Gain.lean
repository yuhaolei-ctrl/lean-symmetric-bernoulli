module

public import Bernoulli.Levels
public import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted Cauchy-Davenport estimate

Distinguish a preferred half of the alphabet and the position of a
largest fiber. The coefficients are 101/100 on ordinary preferred entries,
99/100 on ordinary other entries, and 1/100 less on the distinguished entry.
They allow us to keep track of the loss due to modular wraparound.
-/

@[expose] public section

namespace Bernoulli

open Finset
open scoped Pointwise

variable {q : ℕ} [NeZero q] {G : Type} [DecidableEq G]

noncomputable def gain (U : Finset G) (i x : G) : ℝ :=
  99/100 + ind (x ∈ U) / 50 - ind (x = i) / 100

omit [DecidableEq G] in
theorem gain_nonneg (U : Finset G) (i x : G) : 0 ≤ gain U i x := by
  unfold gain
  linarith only [ind_nonneg (x ∈ U), ind_le (x = i)]

omit [DecidableEq G] in
theorem ind_filter (A : Finset G) (P : G → Prop) [DecidablePred P] :
    ∑ x ∈ A, ind (P x) = (#(A.filter P):ℝ) := by
  have he : (∑ x ∈ A.filter P, (1:ℝ)) = (#(A.filter P):ℝ) := by simp
  rw [← he,sum_filter]
  exact sum_congr rfl (fun x _ => by by_cases h : P x <;> simp [h])

theorem sum_gain {U A : Finset G} {i : G} (h : i ∈ A) :
    ∑ x ∈ A, gain U i x = 99/100 * (#A:ℝ) + (#(A ∩ U):ℝ) / 50 - 1/100 := by
  have h1 : ∑ x ∈ A, ind (x ∈ U) = (#(A ∩ U):ℝ) := by
    rw [← show A.filter (fun x => x ∈ U) = A ∩ U by ext; simp]
    exact ind_filter A _
  have h2 : ∑ x ∈ A, ind (x = i) = 1 := by
    rw [ind_filter, show A.filter (fun x => x = i) = {i} by
      ext x
      by_cases e : x = i <;> simp [e,h]]
    simp
  simp only [gain,sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,← sum_mul,h1,h2,sum_const,nsmul_eq_mul]
  ring

theorem gain_add {U A B C : Finset (ZMod q)} {i j : ZMod q}
    (hq : q.Prime) (hU : 2 * #U ≤ q+1) (hi : i ∈ A) (hj : j ∈ B)
    (hs : A+B ⊆ C) :
    (∑ x ∈ A, gain U i x) + (∑ x ∈ B, gain U j x) ≤ 2 * (#C:ℝ) := by
  rw [sum_gain hi,sum_gain hj]
  have hcd := (ZMod.cauchy_davenport hq ⟨_,hi⟩ ⟨_,hj⟩).trans (card_le_card hs)
  have ha := card_pos.mpr (show A.Nonempty from ⟨_,hi⟩)
  have hb := card_pos.mpr (show B.Nonempty from ⟨_,hj⟩)
  have hap := card_le_univ A
  have hbp := card_le_univ B
  rw [ZMod.card] at hap hbp
  have hu1 := card_le_card (inter_subset_left (s₁ := A) (s₂ := U))
  have hu2 := card_le_card (inter_subset_left (s₁ := B) (s₂ := U))
  have hu3 := card_le_card (inter_subset_right (s₁ := A) (s₂ := U))
  have hu4 := card_le_card (inter_subset_right (s₁ := B) (s₂ := U))
  have he : 99 * #A + 2 * #(A ∩ U) + 99 * #B + 2 * #(B ∩ U) ≤ 200 * #C + 2 := by omega
  have he' : 99 * (#A:ℝ) + 2 * (#(A ∩ U):ℝ) + 99 * (#B:ℝ) + 2 * (#(B ∩ U):ℝ)
      ≤ 200 * (#C:ℝ) + 2 := by exact_mod_cast he
  linarith only [he']

theorem gain_compare (hq : q.Prime) {U : Finset (ZMod q)} (hU : 2 * #U ≤ q+1)
    (a b c : ZMod q → ℝ) (i j : ZMod q)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (ha' : ∀ x, a x ≤ 1) (hb' : ∀ x, b x ≤ 1) (hi : a i = 1) (hj : b j = 1)
    (hs : ∀ x y, a x * b y ≤ c (x+y)^2) :
    (∑ x, gain U i x * a x) + (∑ y, gain U j y * b y) ≤ 2 * ∑ z, c z := by
  apply levels_compare a b c _ _ ha hb hc
  intro t ht
  by_cases ht' : t ≤ 1
  · let A := univ.filter fun x => t ≤ a x
    let B := univ.filter fun x => t ≤ b x
    let C := univ.filter fun x => t ≤ c x
    have hx : i ∈ A := mem_filter.mpr ⟨mem_univ _,hi.symm ▸ ht'⟩
    have hy : j ∈ B := mem_filter.mpr ⟨mem_univ _,hj.symm ▸ ht'⟩
    have he : A+B ⊆ C := by
      intro z hz
      obtain ⟨x,hx',y,hy',rfl⟩ := mem_add.mp hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hh := (mul_le_mul (mem_filter.mp hx').2 (mem_filter.mp hy').2 ht.le
        (ha x)).trans (hs x y)
      nlinarith only [hh,hc (x+y)]
    have h := gain_add hq hU hx hy he
    simpa [A,B,C,sum_filter,ind] using h
  · have h1 (x) : ind (t ≤ a x) = 0 := ind_of_false (fun h => ht' (h.trans (ha' x)))
    have h2 (y) : ind (t ≤ b y) = 0 := ind_of_false (fun h => ht' (h.trans (hb' y)))
    simp only [h1,h2,mul_zero,sum_const_zero,add_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => ind_nonneg _))

/-- A weighted sumset inequality that can be iterated over the coordinates. -/
theorem gain_product (hq : q.Prime) {U : Finset (ZMod q)} (hU : 2 * #U ≤ q+1)
    (a b c : ZMod q → ℝ) (i j : ZMod q)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hi : ∀ x, a x ≤ a i) (hj : ∀ x, b x ≤ b j)
    (hs : ∀ x y, a x * b y ≤ c (x+y)^2) :
    (∑ x, gain U i x * a x) * (∑ y, gain U j y * b y) ≤ (∑ z, c z)^2 := by
  by_cases hai : 0 < a i
  swap
  · have he (x) : a x = 0 := le_antisymm ((hi x).trans (not_lt.mp hai)) (ha x)
    simp only [he,mul_zero,sum_const_zero,zero_mul]
    exact sq_nonneg _
  by_cases hbj : 0 < b j
  swap
  · have he (x) : b x = 0 := le_antisymm ((hj x).trans (not_lt.mp hbj)) (hb x)
    simp only [he,mul_zero,sum_const_zero]
    exact sq_nonneg _
  let r := Real.sqrt (a i * b j)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hai hbj)
  have hr' : r^2 = a i * b j := Real.sq_sqrt (mul_pos hai hbj).le
  have h := gain_compare hq hU (fun x => a x / a i) (fun y => b y / b j)
    (fun z => c z / r) i j (fun x => div_nonneg (ha x) hai.le) (fun x => div_nonneg (hb x) hbj.le)
    (fun x => div_nonneg (hc x) hr.le) (fun x => (div_le_one hai).mpr (hi x))
    (fun x => (div_le_one hbj).mpr (hj x)) (div_self hai.ne') (div_self hbj.ne')
    (fun x y => by
      rw [div_mul_div_comm,div_pow,hr']
      exact div_le_div_of_nonneg_right (hs x y) (mul_pos hai hbj).le)
  let A := ∑ x, gain U i x * a x
  let B := ∑ x, gain U j x * b x
  let C := ∑ z, c z
  have hsum : A / a i + B / b j ≤ 2 * (C / r) := by
    simpa only [A,B,C,div_eq_mul_inv,← mul_assoc,← sum_mul] using h
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => mul_nonneg (gain_nonneg _ _ _) (ha _))
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => mul_nonneg (gain_nonneg _ _ _) (hb _))
  have hsquare := pow_le_pow_left₀ (add_nonneg (div_nonneg hA hai.le)
    (div_nonneg hB hbj.le)) hsum 2
  have he : A / a i * (B / b j) ≤ (C / r)^2 := by
    nlinarith only [hsquare,sq_nonneg (A / a i - B / b j)]
  rw [div_mul_div_comm,div_pow,hr'] at he
  exact (div_le_div_iff_of_pos_right (mul_pos hai hbj)).mp he

end Bernoulli
