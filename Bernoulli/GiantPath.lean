module

public import Bernoulli.GiantZero
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A simultaneous estimate for all primes beyond the sieve range

A path of at most n steps, started near n/2, bounds the probability
of excess corank. One more step tests for a zero coordinate.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

variable {n Q k l N r : ℕ}

theorem giant_path (hr : 1 ≤ r) (hn : n ≤ r+l)
    (hN : n+l ≤ N) (hQ : (N+1)^(4*k) ≤ Q)
    (hp : ∀ j ≥ n, prob (BitSingular (ι := Fin j)) ≤ (1/2:ℝ)^k) :
    prob (GiantDefect Q r (ι := Fin (n+l))) ≤
      (l:ℝ) * ((1+(N:ℝ)^2) * (1/2:ℝ)^k) := by
  induction l generalizing r with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine le_of_eq (prob_of_empty ?_)
    rintro A ⟨p,hp,_,hd⟩
    have : Fact p.Prime := ⟨hp⟩
    have hl := defect_le (binary (ZMod p) A)
    rw [Fintype.card_fin] at hl
    exact hd.not_ge (hl.trans (by omega))
  | succ l ih =>
    have hq : (n+l+1)^(4*k) ≤ Q := (Nat.pow_le_pow_left (by omega : n+l+1 ≤ N+1) _).trans hQ
    refine (giant_step hq hr).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (r := r+1) (by omega) (by omega) (by omega)) ?_
    rw [add_mul,one_mul]
    exact add_le_add (hp _ (by omega)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n+l ≤ N by omega)) _) (by positivity))

theorem giant_defect_bound (hQ : (n+1)^(4*k) ≤ Q)
    (hp : ∀ j ≥ n/2, prob (BitSingular (ι := Fin j)) ≤ (1/2:ℝ)^k) :
    prob (GiantDefect Q 1 (ι := Fin n)) ≤
      (n:ℝ) * ((1+(n:ℝ)^2) * (1/2:ℝ)^k) := by
  have h := giant_path (r := 1) (n := n/2) (l := n-n/2)
    (by omega) (by omega) (by omega) hQ hp
  rw [show n/2 + (n-n/2) = n by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n-n/2 ≤ n by omega)) (by positivity))

theorem giant_zero_bound (hQ : (n+1)^(4*k) ≤ Q)
    (hp : ∀ j ≥ n/2, prob (BitSingular (ι := Fin j)) ≤ (1/2:ℝ)^k) :
    prob (GiantZero Q (ι := Fin (n+1))) ≤ ((n:ℝ)+1)^4 * (1/2:ℝ)^k := by
  refine (giant_zero_step hQ).trans ?_
  have he := add_le_add (giant_defect_bound hQ hp)
    (add_le_add (hp n (by omega)) (le_refl ((n:ℝ)^2 * (1/2:ℝ)^k)))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  calc
    _ = ((n:ℝ)+1)^2 * (1+(n:ℝ)^2) * (1/2:ℝ)^k := by ring
    _ ≤ _ := by
      rw [show ((n:ℝ)+1)^4 = ((n:ℝ)+1)^2 * ((n:ℝ)+1)^2 by ring]
      gcongr
      nlinarith

noncomputable def giantBits (n : ℕ) : ℕ :=
  localBits n / (4*(Nat.log 2 (n+1)+1))

theorem giant_room (n : ℕ) : (n+1)^(4*giantBits n) ≤ primeLimit n := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  refine (Nat.pow_le_pow_left hh.le _).trans ?_
  unfold primeLimit
  rw [← pow_mul,mul_left_comm]
  apply Nat.pow_le_pow_right (by decide)
  unfold giantBits
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

theorem giant_rate :
    ∀ᶠ n : ℕ in atTop, ∀ j ≥ n/2, prob (BitSingular (ι := Fin j)) ≤ (1/2:ℝ)^giantBits n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp singular_exponential
  filter_upwards [eventually_ge_atTop (2*N)] with n hn j hj
  have he := (Nat.div_le_self (localBits n) (4*(Nat.log 2 (n+1)+1))).trans
    (Nat.div_le_div_left (show 10000000000000 ≤ localScale by unfold localScale; omega) (by decide))
  rw [← singular_bit_prob]
  exact (hN _ (by omega)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold giantBits; omega))

theorem giant_zero_eventual :
    ∀ᶠ n : ℕ in atTop, prob (GiantZero (primeLimit n) (ι := Fin (n+1))) ≤
      ((n:ℝ)+1)^4 * (1/2:ℝ)^giantBits n := by
  filter_upwards [giant_rate] with n hn
  exact giant_zero_bound (giant_room n) hn

end Bernoulli
