module

public import Bernoulli.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the truncated moment recursion on accepted cores
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {A : Sample (Fin m)} {v : Fin m → ZMod q} {k : ℕ} {y : ℝ}

noncomputable def wage (n l : ℕ) (z : ℝ) :=
  exp (10^22 * min (z / (2*l)) (length n start))

theorem wage_pos (n l : ℕ) (z : ℝ) : 0 < wage n l z := exp_pos _

theorem wage_one {z : ℝ} (hz : 0 ≤ z) (n l : ℕ) : 1 ≤ wage n l z := by
  apply one_le_exp
  exact mul_nonneg (by positivity) (le_min (by positivity) (length_nonneg _ _))

theorem wage_le (n l : ℕ) (z : ℝ) : wage n l z ≤ exp (10^22 * length n start) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

theorem wage_step {z z' : ℝ} (hz : 0 ≤ z) (hk : z' ≤ z + 2 * log k) (n l : ℕ) :
    wage n l z' ≤ wage n l z * exp (10^22 * min (log k/l) (length n start)) := by
  rw [wage,wage,← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := length_nonneg n start
  have hu : 0 ≤ z / (2*l) := by positivity
  have hv : 0 ≤ log k / l := div_nonneg (log_natCast_nonneg _) (by positivity)
  have he : z' / (2*l) ≤ z / (2*l) + log k / l := by
    refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    rw [add_div,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rcases le_total (length n start) (z/(2*l)) with h|h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hv hs))
  rw [min_eq_left h]
  rcases le_total (length n start) (log k/l) with f|f
  · rw [min_eq_right f]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left hu)
  rw [min_eq_left f]
  exact (min_le_left _ _).trans he

noncomputable def capacity (n j : ℕ) : ℝ := n / (max 1 j:ℕ)

theorem capacity_nonneg (n j : ℕ) : 0 ≤ capacity n j := by unfold capacity; positivity

theorem capacity_le (n j : ℕ) : capacity n j ≤ n := by
  unfold capacity
  exact div_le_self (by positivity) (by exact_mod_cast le_max_left 1 j)

theorem card_cap (w : Window n l u) (hm : m ≤ n) (ha : ¬BitSingular A)
    (j : ℕ) {v : Fin m → ZMod q} (hv : v ∈ nullGroup q A)
    (he : addOrderOf v = pivot (nullGroup q A) j) :
    addOrderOf v ≤ n.factorial ∧ log (addOrderOf v) ≤ capacity n j*l := by
  let K := nullGroup q A
  have hc : Nat.card K ≤ n.factorial := (null_le_det q ha).trans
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

theorem accepted_moment (w : Window n l u) (hm : m ≤ n) (ha : Accepted q n l u A)
    (j : ℕ) (b : Bool) :
    mean (fun x => wage n l (W (nullGroup q (border A (pack b x))) (j+1))) ≤
      wage n l (W (nullGroup q A) (j+2)) * exp (fee n l u (capacity n j)) := by
  obtain ⟨v,hv,he,hs⟩ := profile_step q A j
  obtain ⟨hd,hp⟩ := card_cap w hm ha.1 j hv he
  have h := row_mean w ha hv hd (capacity_nonneg n j) (capacity_le n j) hp
  refine le_trans (mean_mono ?_) ((mean_const_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left h (wage_pos _ _ _).le))
  intro x
  obtain ⟨k,hk,hh,hw⟩ := hs b x
  rw [← he] at hk
  exact (wage_step (W_nonneg _ _) hw _ _).trans
    (mul_le_mul_of_nonneg_left (row_le w hk hh) (wage_pos _ _ _).le)

end Bernoulli.Profile
