module

public import Bernoulli.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit costs for the fourth kernel moment

The fourth power of the kernel size is q to the power 4k when the
codimension is k. We keep the coarse factor 2^n, which is sufficient
for subsequent summation over a small set of coefficients.
-/

@[expose] public section

namespace Bernoulli

open Module Finset

variable {q m n k l : ℕ}

theorem decay_power (h : FieldRange q m) (hl : 20000*m ≤ l) :
    (q:ℝ)^4 * (1000/1001:ℝ)^l ≤ 1 := by
  have hi : (2:ℝ) ≤ (1001/1000:ℝ)^1000 := by
    have ht := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) 1000
    convert ht using 1 <;> norm_num
  have h1 : (q:ℝ)^4 ≤ (2:ℝ)^(20*m) := by
    have h2 : (q:ℝ) ≤ (2:ℝ)^(5*m) := by exact_mod_cast h.2.2
    exact (pow_le_pow_left₀ (by positivity) h2 4).trans_eq (by
      rw [← pow_mul,show 5*m*4 = 20*m by ring])
  have h2 : (2:ℝ)^(20*m) ≤ (1001/1000:ℝ)^l := by
    refine (pow_le_pow_left₀ (by norm_num) hi (20*m)).trans ?_
    rw [← pow_mul,show 1000*(20*m) = 20000*m by ring]
    exact pow_le_pow_right₀ (by norm_num) hl
  refine (mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity :
    0 ≤ (1000/1001:ℝ)^l)).trans_eq ?_
  rw [← mul_pow,show (1001/1000:ℝ)*(1000/1001)=1 by norm_num,one_pow]

theorem decay_weight (h : FieldRange q m) (hl : 20000*m ≤ l) (k : ℕ) :
    (q:ℝ)^(4*k) * ((1000/1001:ℝ)^k)^l ≤ 1 := by
  rw [← pow_mul,mul_comm k l,pow_mul,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) (decay_power h hl)

theorem low_cost_small (h : FieldRange q m) (hn : 100*m ≤ n)
    {u : ℝ} (hu : 0 ≤ u) (hk : u ≤ (1/2:ℝ)^(m*k)) :
    (q:ℝ)^(4*k) * u^k ≤ 2^n := by
  have he : (q:ℝ)^(4*k) ≤ (2:ℝ)^(20*m*k) := by
    have h0 : (q:ℝ) ≤ (2:ℝ)^(5*m) := by exact_mod_cast h.2.2
    refine (pow_le_pow_left₀ (by positivity) h0 (4*k)).trans_eq ?_
    rw [← pow_mul,show 5*m*(4*k) = 20*m*k by ring]
  refine (mul_le_mul he (pow_le_pow_left₀ hu hk k) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hh : 20*k ≤ 100 + k*k := by nlinarith [sq_nonneg ((k:ℤ) - 10)]
  calc
    20*m*k = m*(20*k) := by ring
    _ ≤ m*(100+k*k) := Nat.mul_le_mul_left m hh
    _ = 100*m + m*k*k := by ring
    _ ≤ _ := Nat.add_le_add_right hn _

theorem low_cost_pivot (h : FieldRange q m) (hl : 20000*m ≤ l) (hk : k ≤ n)
    {u : ℝ} (hu : 0 ≤ u) (hp : u ≤ 2 * (63/64:ℝ)^l) :
    (q:ℝ)^(4*k) * u^k ≤ 2^n := by
  have he : (q:ℝ)^4 * u ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (q:ℝ)^4)).trans ?_
    rw [mul_left_comm]
    have hh := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (63/64:ℝ) ≤ 1000/1001) l)
      (by positivity : 0 ≤ (q:ℝ)^4)).trans (decay_power h hl)
    exact mul_le_of_le_one_right (by norm_num) hh
  rw [pow_mul,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he k).trans
    (pow_le_pow_right₀ (by norm_num) hk)

theorem high_ratio {u v : ℝ} (h : u ≤ (1000/1001:ℝ)^k * v + (1/2:ℝ)^(2*m*k))
    (hh : (1/2:ℝ)^(m*k) < u) (hu : u ≤ 1) :
    u ≤ 2 * (1000/1001:ℝ)^k * v := by
  have hp : 1 ≤ m*k := by
    by_contra! hlt
    rw [show m*k = 0 by omega,pow_zero] at hh
    exact (not_lt.mpr hu) hh
  have he : (1/2:ℝ)^(2*m*k) ≤ (1/2:ℝ)^(m*k+1) := by
    rw [mul_assoc]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at he
  linarith only [he,hh,h]

theorem high_cost (h : FieldRange q m) (hl : 20000*m ≤ l) (hn : 2*l ≤ n)
    {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (he : u ≤ 2 * (1000/1001:ℝ)^k * v) :
    (q:ℝ)^(4*k) * u^(k+l) ≤ 2^n * (v/2)^l := by
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hu hu' (Nat.le_add_left l k)).trans (pow_le_pow_left₀ hu he l))
    (by positivity : 0 ≤ (q:ℝ)^(4*k))).trans ?_
  calc
    _ = ((q:ℝ)^(4*k) * ((1000/1001:ℝ)^k)^l) * ((2:ℝ)^(2*l) * (v/2)^l) := by
      rw [pow_mul (2:ℝ),← mul_pow,show (2:ℝ)^2*(v/2) = 2*v by ring]
      simp only [mul_pow]
      ring
    _ ≤ 1 * ((2:ℝ)^n * (v/2)^l) := mul_le_mul (decay_weight h hl k)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity))
      (by positivity) (by norm_num)
    _ = _ := one_mul _

end Bernoulli
