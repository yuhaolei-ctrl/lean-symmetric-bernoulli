module

public import Bernoulli.ShiftRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Unconditional exponential upper bound in the sign model
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Matrix

theorem exponential_absorb :
    ∀ᶠ n : ℕ in atTop, n * (5 * (1/2:ℝ)^(n/549755813888)) ≤
      (1/2:ℝ)^((n+1)/2199023255552) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (21990232555520:ℝ)
  rw [mul_zero] at ht
  have hj : Tendsto (fun n : ℕ => (n+1)/2199023255552) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (2199023255552*c)] with n hn
    omega
  filter_upwards [hj.eventually (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))),
    eventually_ge_atTop 2199023255552] with n he hn
  let j := (n+1)/2199023255552
  change 21990232555520 * ((j:ℝ)^1 * (1/2:ℝ)^j) < 1 at he
  rw [pow_one,← mul_assoc] at he
  have h1 : (n:ℝ)*5 ≤ 21990232555520 * (j:ℝ) := by
    exact_mod_cast (show n*5 ≤ 21990232555520*j by unfold j; omega)
  have h2 : j+j ≤ n/549755813888 := by unfold j; omega
  rw [← mul_assoc]
  refine (mul_le_mul h1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2)
    (by positivity) (by positivity)).trans ?_
  rw [pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) he.le

theorem shifted_singular_exp :
    ∀ᶠ n : ℕ in atTop, ∀ T : Matrix (Fin n) (Fin n) ℤ, Tᵀ = T →
      prob (fun A => (intBits A + T).det = 0) ≤ (1/2:ℝ)^((n+1)/2199023255552) := by
  filter_upwards [exponential_absorb,eventually_ge_atTop 137438953472] with n he hn T hs
  exact (shifted_singular_finite hn T hs).trans he

theorem singular_exponential :
    ∀ᶠ n : ℕ in atTop, p n ≤ (1/2:ℝ)^(n/2199023255552) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp exponential_absorb
  filter_upwards [eventually_ge_atTop (N+137438953473)] with n hn
  obtain _|n := n
  · omega
  exact (sign_singular_finite (n := n) (by omega)).trans (hN n (by omega))

end Bernoulli
