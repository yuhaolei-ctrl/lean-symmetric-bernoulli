module

public import Bernoulli.FixedTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential inverse-form estimate at any fixed real target
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Filter

variable {n : ℕ}

theorem fixed_quad_finite (hn : 137438953472 ≤ n) {y : Fin (n+1) → ℤ}
    (hy : y ≠ 0) (b : ℝ) :
    prob (fun A => FixedQuad (realVec y) b (bits A)) ≤
      2 * (((n+1:ℕ):ℝ) * (5 * (1/2:ℝ)^(n/549755813888))) := by
  have hm : 0 < linearBits (n/2) := by unfold linearBits; omega
  obtain ⟨q,hq,hf,_⟩ := field_exists hm
  have : Fact q.Prime := ⟨hq⟩
  have hk : 4 * (n/549755813888) ≤ linearBits (n/2) := by unfold linearBits; omega
  have hs := seed_linear_ok hm
  obtain ⟨v,a,rfl,ha,hv⟩ := primitive_vector hy
  obtain ⟨t,ht⟩ := fixed_common_target q v (b/(a:ℝ)^2)
  let P := fun A : Sample (Fin (n+1)) => (binary (ZMod q) A).det = 0
  let Q := fun A : Sample (Fin (n+1)) => FixedQuad (fun i => (v i : ZMod q)) t (binary (ZMod q) A)
  have hp : prob P ≤ ((n+1:ℕ):ℝ) * (5 * (1/2:ℝ)^(n/549755813888)) := by
    have hl := shifted_singular_mod (n := n+1) hf (by omega) hk 0 (by simp)
    simpa only [P,add_zero] using hl
  rw [two_mul]
  refine le_trans ?_ ((prob_or_le P Q).trans
    (add_le_add hp (fixed_mod_bound hf hs hk (hv q) t)))
  apply prob_mono
  intro A hA
  by_cases he : P A
  · exact Or.inl he
  exact Or.inr (ht A (hA.divide ha) he)

/-- Uniform in the integer input (except zero) and in the real target. -/
theorem fixed_quad_exp :
    ∀ᶠ n : ℕ in atTop, ∀ y : Fin n → ℤ, y ≠ 0 → ∀ b : ℝ,
      prob (fun A => FixedQuad (realVec y) b (bits A)) ≤ (1/2:ℝ)^(n/4398046511104) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp exponential_absorb
  filter_upwards [eventually_ge_atTop (N+17592186044416)] with n hn
  obtain _|n := n
  · omega
  intro y hy b
  refine (fixed_quad_finite (by omega) hy b).trans ?_
  have he := hN n (by omega)
  have h1 : 2 * ((n+1:ℕ):ℝ) ≤ 4 * n := by
    exact_mod_cast (show 2*(n+1) ≤ 4*n by omega)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤
    5 * (1/2:ℝ)^(n/549755813888))).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have hl : (n+1)/4398046511104 + 2 ≤ (n+1)/2199023255552 := by omega
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [pow_add]
  ring

end Bernoulli
