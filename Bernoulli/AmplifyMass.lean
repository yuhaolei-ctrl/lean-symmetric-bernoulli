module

public import Bernoulli.Amplify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Lower bound for the iterated functional

At each node allow one exceptional coordinate value. All other branches
gain a factor 101/100. The estimate counts the branches which fail to gain
often enough by comparing at two thresholds.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {q : ℕ} [NeZero q] {U : Finset (ZMod q)} {r : ZMod q → ℝ}

/-- A discount that is effective outside the preferred half. -/
structure Discount (U : Finset (ZMod q)) (r : ZMod q → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ r x
  le_one : ∀ x, r x ≤ 1
  outside : ∀ x ∉ U, r x ≤ 49/50

omit [NeZero q] in
theorem Discount.gain_self (h : Discount U r) (x : ZMod q) : r x ≤ gain U x x := by
  rw [gain,ind_of_true (rfl : x = x)]
  by_cases hx : x ∈ U
  · rw [ind_of_true hx]
    linarith only [h.le_one x]
  · rw [ind_of_false hx]
    linarith only [h.outside x hx]

omit [NeZero q] in
theorem Discount.gain_other (h : Discount U r) {x i : ZMod q} (hi : x ≠ i) :
    101/100 * r x ≤ gain U i x := by
  rw [gain,ind_of_false hi]
  by_cases hx : x ∈ U
  · rw [ind_of_true hx]
    linarith only [h.le_one x]
  · rw [ind_of_false hx]
    linarith only [h.outside x hx]

theorem combine_mass (h : Discount U r) (a b : ZMod q → ℝ)
    {k l : ℕ} (hl : (q:ℝ) ≤ (101/100:ℝ)^l)
    (hb : ∀ x, 0 ≤ b x) (hrec : ∀ x t, 0 < t → a x ≤ b x / t + 2^k * t^l)
    (t : ℝ) (ht : 0 < t) :
    ∑ x, r x * a x ≤ combine U b / t + 2^(k+1) * t^l := by
  let i := peak b
  let e := (2:ℝ)^k * t^l
  let e' := (2:ℝ)^k * (t / (101/100))^l
  have hep : 0 ≤ e := by unfold e; positivity
  have hep' : 0 ≤ e' := by unfold e'; positivity
  have hcost : (q:ℝ) * e' ≤ e := by
    calc
      (q:ℝ) * e' ≤ (101/100:ℝ)^l * e' := mul_le_mul_of_nonneg_right hl hep'
      _ = e := by unfold e e'; rw [mul_left_comm,← mul_pow,mul_div_cancel₀ _ (by norm_num : (101/100 : ℝ) ≠ 0)]
  have hpt (x : ZMod q) : r x * a x ≤ gain U i x * b x / t + (e' + ind (x = i) * e) := by
    by_cases hx : x = i
    · subst x
      rw [ind_of_true rfl,one_mul]
      have he := mul_le_mul_of_nonneg_left (hrec i t ht) (h.nonneg i)
      rw [mul_add,← mul_div_assoc] at he
      exact he.trans (add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.gain_self i) (hb i)) ht.le)
        ((mul_le_of_le_one_left hep (h.le_one i)).trans (le_add_of_nonneg_left hep')))
    · rw [ind_of_false hx,zero_mul,add_zero]
      have he := mul_le_mul_of_nonneg_left
        (hrec x (t / (101/100)) (by positivity)) (h.nonneg x)
      rw [mul_add,show r x * (b x / (t / (101/100))) = 101/100 * r x * b x / t by
        field_simp] at he
      exact he.trans (add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.gain_other hx) (hb x)) ht.le)
        (mul_le_of_le_one_left hep' (h.le_one x)))
  have hi : ∑ x, ind (x = i) = 1 := by
    rw [ind_filter,show univ.filter (fun x => x = i) = {i} by ext; simp]
    simp
  refine (sum_le_sum (s := univ) (fun x _ => hpt x)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    ← sum_mul,hi,one_mul]
  have hdiv : ∑ x, gain U i x * b x / t = combine U b / t := by
    simp only [combine,i,div_eq_mul_inv,← sum_mul]
  rw [hdiv]
  apply add_le_add le_rfl
  rw [pow_succ]
  change (q:ℝ) * e' + e ≤ _
  unfold e at *
  linarith only [hcost]

/-- Weighted mass seen by the good coordinates. -/
noncomputable def productMass {k : ℕ} (r : ZMod q → ℝ) (a : Grid q k → ℝ) : ℝ :=
  ∑ v, (∏ i, r (v i)) * a v

theorem productMass_succ {k : ℕ} (r : ZMod q → ℝ) (a : Grid q (k+1) → ℝ) :
    productMass r a = ∑ x, r x * productMass r (sectionAt a x) := by
  unfold productMass
  rw [sum_sectionAt]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [sectionAt,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem amplify_mass (h : Discount U r) {k l : ℕ} (hl : (q:ℝ) ≤ (101/100:ℝ)^l)
    (a : Grid q k → ℝ) (ha : ∀ x, 0 ≤ a x) (ha' : ∀ x, a x ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    productMass r a ≤ amplify U k a / t + 2^k * t^l := by
  induction k generalizing t with
  | zero =>
    rw [productMass,sum_eq_single (0 : Grid q 0)]
    · simp only [Finset.univ_eq_empty,prod_empty,one_mul,amplify,pow_zero]
      rcases le_total t 1 with hl'|hl'
      · exact (le_div_self (ha _) ht hl').trans (le_add_of_nonneg_right (by positivity))
      · exact ((ha' _).trans (one_le_pow₀ hl')).trans (le_add_of_nonneg_left (div_nonneg (ha _) ht.le))
    · exact fun i _ hi => (hi (Subsingleton.elim _ _)).elim
    · exact fun h => (h (mem_univ _)).elim
  | succ k ih =>
    rw [productMass_succ,amplify]
    exact combine_mass h _ _ hl (fun x => amplify_nonneg _ _ (fun _ => ha _))
      (fun x => ih (sectionAt a x) (fun _ => ha _) (fun _ => ha' _)) t ht

end Bernoulli
