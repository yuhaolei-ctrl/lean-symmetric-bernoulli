module

public import Bernoulli.MinorProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A controlled pivot vector for either kind of intermediate matrix
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}

theorem subgroup_cap (w : Window n l u) (hm : m ≤ n) (ha : ¬BitSingular A)
    {K : AddSubgroup (Fin m → ZMod q)} (hs : K ≤ nullGroup q A) (j : ℕ) (hv : v ∈ K)
    (he : addOrderOf v = pivot K j) :
    addOrderOf v ≤ n.factorial ∧ log (addOrderOf v) ≤ capacity n j*l := by
  have hc : Nat.card K ≤ n.factorial := (AddSubgroup.card_le_of_le hs).trans <|
    (null_le_det q ha).trans
    ((intBits_det_le A).trans (Nat.factorial_le hm))
  have hu := addOrderOf_dvd_natCard (⟨v,hv⟩ : K)
  rw [← AddSubgroup.addOrderOf_coe] at hu
  have h0 := Nat.le_of_dvd Nat.card_pos hu
  have ht : log (Nat.card K) ≤ n * (l:ℝ) := by
    have h1 := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (hc.trans (Nat.factorial_le_pow _)))
    rw [Nat.cast_pow,log_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((log_le_log
      (by linarith only [Size.npos w] : (0:ℝ) < n)
      (show (n:ℝ) ≤ n+1 by linarith)).trans w.log_upper) (Nat.cast_nonneg _))
  refine ⟨h0.trans hc,?_⟩
  cases j with
  | zero =>
    simp only [capacity,max_eq_left (Nat.zero_le 1),Nat.cast_one,div_one]
    exact (log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _)) (Nat.cast_le.mpr h0)).trans ht
  | succ j =>
    rw [he,capacity,max_eq_right (Nat.succ_pos j),div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),mul_comm]
    exact (pivot_bound K _).trans ht

theorem cap_anti {i : ℕ} (h : i ≤ j) (n : ℕ) : capacity n j ≤ capacity n i := by
  rw [capacity,capacity]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_le.mpr (max_le_max le_rfl h))

def Prepared (q : ℕ) [NeZero q] (n l u j : ℕ) (A : Sample (Fin m)) :=
  ∃ v ∈ nullGroup q A, addOrderOf v = pivot (nullGroup q A) j ∧
    Control n l u (capacity n (j-1)) v

theorem prepared (w : Range n l u) (hm : m ≤ n) (hn : 99*n ≤ 100*m)
    (ha : Regular q n l u A) (j : ℕ) : Prepared q n l u j A := by
  obtain ⟨v,hv⟩ := (pivot_best (nullGroup q A) j).realized
  rw [← AddSubgroup.addOrderOf_coe] at hv
  obtain ⟨hd,he⟩ := card_cap w.window hm ha.1.1 j v.property hv
  exact ⟨v,v.property,hv,control w hm hn ha v.property hd (capacity_nonneg _ _) (capacity_le _ _)
    (he.trans (mul_le_mul_of_nonneg_right (cap_anti (Nat.sub_le _ _) _) (Nat.cast_nonneg _)))⟩

theorem pad_prepared (w : Range n l u) (hm : m ≤ n) (hn : 99*n ≤ 100*m)
    {C : Sample (Fin (m+1))} {i : Fin (m+1)} (ha : Regular q n l u (minorAt i C))
    (j : ℕ) : Prepared q n l u (j+1) C := by
  let d := pivot (nullGroup q C) (j+1)
  obtain ⟨x,hx⟩ := (pivot_best (inside q i C) j).realized
  rw [← AddSubgroup.addOrderOf_coe] at hx
  obtain ⟨hd,he⟩ := subgroup_cap w.window hm ha.1.1 (show inside q i C ≤ _ from inf_le_left)
    j x.property hx
  have hdv : d ∣ addOrderOf x.val := by rw [hx]; exact (inter_minor q i C).dvd j
  let y := (addOrderOf x.val/d) • x.val
  have hy : y ∈ inside q i C := (inside q i C).nsmul_mem x.property _
  have ho : addOrderOf y = d := order_slice x.val hdv
  have hl : addOrderOf y ≤ addOrderOf x.val := ho.le.trans (Nat.le_of_dvd (addOrderOf_pos _) hdv)
  have hc := control w hm hn ha hy.1 (hl.trans hd) (capacity_nonneg n j) (capacity_le n j)
    ((log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _)) (Nat.cast_le.mpr hl)).trans he)
  exact ⟨_,pad_mem hy,(pad_order _ y).trans ho,hc.pad_row _⟩

end Edge

end Bernoulli.Profile
