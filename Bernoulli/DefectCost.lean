module

public import Bernoulli.MultiTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bound for large coranks on an independent square block
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

theorem prob_markov {Ω : Type} [Fintype Ω] (P : Ω → Prop) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x) (a : ℝ) (ha : ∀ x, P x → a ≤ f x) :
    a * prob P ≤ mean f := by
  rw [prob_eq_mean,← mean_const_mul]
  apply mean_mono
  intro x
  by_cases h : P x
  · rw [ind_of_true h,mul_one]
    exact ha x h
  · rw [ind_of_false h,mul_zero]
    exact hf x

variable {q m d k n : ℕ}

theorem defect_cost (h : FieldRange q m) (hn : n ≤ m*k) (hd : 0 < d) (hk : 100*d ≤ k)
    {p : ℝ}
    (he : (q:ℝ)^(k*(2*d))*p ≤ (2:ℝ)^(1+2*n+100*m*d*d)) :
    p ≤ (1/2:ℝ)^(4*n*d) := by
  have hm := h.1
  have hk' : 0 < k := by omega
  have hj : 1 ≤ m*k := Nat.mul_pos hm hk'
  have h1 : 1+2*n+100*m*d*d+4*n*d ≤ 4*m*(k*(2*d)) := by
    have h2 : 100*m*d*d ≤ m*k*d := by
      rw [show 100*m*d*d = m*(100*d)*d by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
    have h3 : n*d ≤ m*k*d := Nat.mul_le_mul_right d hn
    have h4 : m*k ≤ m*k*d := Nat.le_mul_of_pos_right _ hd
    rw [show 4*m*(k*(2*d)) = 8*(m*k*d) by ring, mul_assoc 4 n d]
    omega
  have hq : (2:ℝ)^(4*m) ≤ q := by exact_mod_cast h.2.1
  rw [one_div_pow,le_div_iff₀ (by positivity),mul_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^(k*(2*d)) by
    have : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq
    positivity)
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^(4*n*d))).trans ?_
  rw [← pow_add,add_comm]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h1).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hq _

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fact q.Prime]

theorem offBlock_tail (h : FieldRange q m) (hlo : 40000*(m*d) ≤ Fintype.card ι)
    (hhi : Fintype.card ι ≤ m*k) (hd : 0 < d) (hk : 100*d ≤ k)
    (T : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q)) :
    prob (fun b : ι × ι → Bool => k ≤ defect (offBlock (fieldBit ∘ b) + T)) ≤
      (1/2:ℝ)^(4*Fintype.card ι*d) := by
  refine defect_cost h hhi hd hk (le_trans ?_
    ((offBlock_moment T d).trans (power_moment h hd hlo)))
  apply prob_markov _ _ (fun _ => by positivity)
  intro b hb
  exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
    (Nat.mul_le_mul_right _ hb)

end Bernoulli
