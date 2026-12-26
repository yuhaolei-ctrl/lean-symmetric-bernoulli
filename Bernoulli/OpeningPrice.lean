module

public import Bernoulli.EligiblePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic saving on the quadratic scale for any fixed geometric budget
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}
open Bernoulli.Frame Exchange
set_option exponentiation.threshold 3000
open Plane
variable {K : ℝ}

theorem digits_opening (n : ℕ) : (digits n:ℝ)^5 ≤ (2:ℝ)^opening n := by
  have hp : (digits n)^5 ≤ (2:ℕ)^opening n := by
    have hd := digits_upper (digits n)
    refine (Nat.pow_le_pow_left hd.le 5).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold opening heights; omega)
  exact_mod_cast hp

noncomputable def coefficient (K : ℝ) : ℝ := 10*4096*codeCost K*423^4*unitCost

theorem digits_cost (n : ℕ) :
    (420*(digits n:ℝ)+3)^4 * digits n ≤ 423^4 * (2:ℝ)^opening n := by
  have hd : (1:ℝ) ≤ digits n := by exact_mod_cast digits_pos n
  have hh : (420*(digits n:ℝ)+3)^4 ≤ (423*(digits n:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (digits_opening n) (by norm_num)

theorem price_bound (n : ℕ) (K : ℝ) :
    retainedPrice n (digits n) (opening n) K * digits n ≤
      coefficient K * ((n:ℝ)+3)^2 := by
  have hc := codeCost_pos K
  have hu := unitCost_pos
  have h0 : (n:ℝ) * (n+1) ≤ ((n:ℝ)+3)^2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hd := digits_cost n
  rw [retainedPrice,band,floorCost,one_mul,coefficient]
  calc
    _ = (10*4096*codeCost K*unitCost) *
        ((n:ℝ)*(n+1) * (((420*(digits n:ℝ)+3)^4*digits n) / 2^opening n)) := by ring
    _ ≤ (10*4096*codeCost K*unitCost) * (((n:ℝ)+3)^2 * 423^4) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul h0
        ((div_le_iff₀ (by positivity)).mpr hd) (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem price_budget (hn : digits n ≤ n) (K : ℝ) :
    (retainedPrice n (digits n) (opening n) K + 1) * digits n ≤
      (coefficient K + 1) * ((n:ℝ)+3)^2 := by
  rw [add_mul,add_mul,one_mul,one_mul]
  refine add_le_add (price_bound n K) ((Nat.cast_le.mpr hn).trans ?_)
  linarith only [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]

end Bernoulli.Transfer
