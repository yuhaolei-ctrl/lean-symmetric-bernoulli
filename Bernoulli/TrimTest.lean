module

public import Bernoulli.CyclicAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing a large divisor to a bounded test or a single prime
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {d k : ℕ} {z : ℝ}

noncomputable def small (d : ℕ) (z : ℝ) : Finset ℕ :=
  d.divisors.filter fun k => log k ≤ z

noncomputable def tests (d : ℕ) (z : ℝ) : Finset ℕ :=
  (small d z ∪ d.primeFactors).filter fun k => z ≤ 10^6 * log k

theorem test_spec (h : k ∈ tests d z) : k ∣ d ∧ z ≤ 10^6 * log k := by
  obtain ⟨h,hh⟩ := mem_filter.mp h
  refine ⟨?_,hh⟩
  rcases mem_union.mp h with hk|hk
  · exact (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
  · exact (Nat.mem_primeFactors.mp hk).2.1

theorem trim (h0 : 0 ≤ z) (hd : 0 < d) (hk : k ∣ d) (hz : z ≤ 10^6 * log k) :
    ∃ i ∈ tests d z, i ∣ k := by
  have hk' := Nat.pos_of_dvd_of_pos hk hd
  let s := k.divisors.filter fun (i : ℕ) => z ≤ 10^6 * log i
  have hs : s.Nonempty := ⟨k,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hk'.ne'⟩,hz⟩⟩
  let i := s.min' hs
  have hi : i ∈ s := min'_mem s hs
  obtain ⟨hu,hz'⟩ := mem_filter.mp hi
  have hik := (Nat.mem_divisors.mp hu).1
  have hid := hik.trans hk
  have hp := Nat.pos_of_mem_divisors hu
  by_cases h : log i ≤ z
  · exact ⟨i,mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hid,hd.ne'⟩,h⟩),hz'⟩,hik⟩
  have hn : i ≠ 1 := by
    intro he
    simp only [he,Nat.cast_one,log_one,mul_zero] at hz' h
    linarith
  obtain ⟨p,pp,hpi⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨a,ha⟩ := hpi
  have hap : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hp : 0 < p*a)
  have hal : a < i := by
    rw [ha]
    exact (one_mul a).symm.trans_lt (Nat.mul_lt_mul_of_pos_right pp.one_lt hap)
  have ham : ¬z ≤ 10^6 * log a := by
    intro ht
    have had : a ∣ i := ⟨p,by rw [ha,mul_comm]⟩
    have he : a ∈ s := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨had.trans hik,hk'.ne'⟩,ht⟩
    exact hal.not_ge (min'_le s a he)
  have hh : p ∣ k := (show p ∣ i from ⟨a,ha⟩).trans hik
  refine ⟨p,mem_filter.mpr ⟨mem_union_right _ (Nat.mem_primeFactors.mpr
    ⟨pp,hh.trans hk,hd.ne'⟩),?_⟩,hh⟩
  rw [ha,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr pp.ne_zero)
    (Nat.cast_ne_zero.mpr hap.ne')] at h
  linarith only [h,ham,log_natCast_nonneg a]

theorem small_count (w : Window n l u) {r y x : ℝ} (hr : 1 ≤ r) (hd : log d ≤ y*l) :
    (#(small d ((l:ℝ)*x)):ℝ) ≤ exp (root l*l + 100*y*exp (-r) + 100*r*x) := by
  have hl : 0 < (l:ℝ) := by linarith only [Size.positive w]
  have hr' : 0 ≤ 100*r/l := div_nonneg (by linarith only [hr]) hl.le
  have hs : (#(small d ((l:ℝ)*x)):ℝ) * exp (-(100*r*x)) ≤ mass (100*r/l) d := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show small d (l*x) ⊆ d.divisors from
      filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
    refine sum_le_sum fun i hi => exp_le_exp.mpr (neg_le_neg ?_)
    exact (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 hr').trans_eq
      (by rw [← mul_assoc,div_mul_cancel₀ _ hl.ne'])
  rw [exp_add,← div_inv_eq_mul (exp _) (exp _),← exp_neg,le_div_iff₀ (exp_pos _)]
  exact hs.trans (rankin hl hr (Size.root_log w) hd)

end Bernoulli.Profile
