module

public import Bernoulli.DivisorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform Rankin bound at a moving logarithmic scale
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real

variable {a b d p k : ℕ} {t l r x : ℝ}

def few (a d : ℕ) := d.primeFactors ∩ range a

theorem log_prime_lb (hp : p.Prime) : (1/2:ℝ) ≤ log p := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hi : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact le_trans (by norm_num at h; linarith) (log_le_log (by norm_num) hi)

theorem rankin_prime (hl : 0 < l) (ht : 1 ≤ t) (ha : l ≤ 100 * log a)
    (hp : p.Prime) (hk : 0 < k) :
    mass (100*t/l) (p^k) ≤ exp (#(few a (p^k)) * l +
      100 * exp (-t) / l * log ((p^k:ℕ):ℝ)) := by
  rw [mass_prime hp,few,Nat.primeFactors_pow _ hk.ne',hp.primeFactors,Nat.cast_pow,log_pow]
  have h0 : 0 ≤ 100 * exp (-t) / l * (k * log p) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (log_natCast_nonneg _))
  by_cases h : p < a
  · have hh : {p} ∩ range a = ({p} : Finset ℕ) :=
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_range.mpr h))
    rw [hh,card_singleton,Nat.cast_one,one_mul]
    refine (sum_slow_le hl ?_ _).trans (exp_le_exp.mpr (le_add_of_nonneg_right h0))
    rw [← mul_assoc,mul_div_cancel₀ _ hl.ne']
    nlinarith only [ht,mul_le_mul_of_nonneg_left (log_prime_lb hp) (by linarith : 0 ≤ t)]
  have h1 : l ≤ 100 * log p := ha.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by
      by_contra! he
      have he' := (Nat.cast_eq_zero.mp (le_antisymm he (Nat.cast_nonneg _)))
      simp [he'] at ha
      linarith) (Nat.cast_le.mpr (le_of_not_gt h))) (by norm_num))
  refine (sum_geometric_le (exp_pos _).le _).trans (exp_le_exp.mpr ?_)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have he : exp (-(100*t/l * log p)) ≤ exp (-t) := by
    rw [exp_le_exp,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ hl]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t)]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ k * exp (-t))]

theorem rankin_split (hl : 0 < l) (ht : 1 ≤ t) (ha : l ≤ 100 * log a) (d : ℕ) :
    mass (100*t/l) d ≤ exp (#(few a d) * l + 100 * exp (-t) / l * log d) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => simp [mass]; positivity
  | one => simp [mass,few]
  | prime_pow p k hp hk => exact rankin_prime hl ht ha hp hk
  | coprime m n hm hn hmn hi hj =>
    have hu : few a (m*n) = few a m ∪ few a n := by
      rw [few,few,few,Nat.primeFactors_mul (by omega) (by omega),union_inter_distrib_right]
    have hd : Disjoint (few a m) (few a n) :=
      hmn.disjoint_primeFactors.mono inter_subset_left inter_subset_left
    refine (mass_mul (by omega) (by omega) _).trans
      ((mul_le_mul hi hj (mass_nonneg _ _) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,hu,card_union_of_disjoint hd,Nat.cast_add,Nat.cast_mul,
      log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    congr 1
    ring

theorem rankin (hl : 0 < l) (ht : 1 ≤ t) (ha : l ≤ 100 * log a)
    (hd : log d ≤ x * l) :
    mass (100*t/l) d ≤ exp (a*l + 100*x*exp (-t)) := by
  refine (rankin_split hl ht ha d).trans (exp_le_exp.mpr (add_le_add ?_ ?_))
  · have h : #(few a d) ≤ a := (card_le_card inter_subset_right).trans_eq (card_range _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hl.le
  · rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    nlinarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 100 * exp (-t))]

end Bernoulli.Profile
