module

public import Bernoulli.LargeFan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential bound uniform in the cyclic modulus and target
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}
open Cube

namespace Range

variable (w : Range n l u m)
include w

theorem hundred : 100 ≤ n := by
  refine le_trans ?_ w.window.large
  have h := w.window.small
  exact le_trans (by decide : 100 ≤ (2:ℕ)^7)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem reserve : 100*m ≤ n := by
  have h := w.window.small
  have he : 100 ≤ 2^(3*u) := le_trans (by decide : 100 ≤ (2:ℕ)^7)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ he).trans w.small

theorem total (hq : q ≤ 2^m) :
    exp (-60*n) + ((q:ℝ)*(3/5)^n + (1/2)^(60*n)) ≤ (1/2:ℝ)^(n/4) := by
  have h1 : exp (-60*n) ≤ (1/2:ℝ)^(n/2) := by
    refine le_trans (b := (1/2:ℝ)^n) ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    rw [mul_comm,exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (60:ℝ)])
  have h2 : (3/5:ℝ)^n ≤ (1/2:ℝ)^(n/2) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5)
      (by norm_num) (show 2*(n/2) ≤ n by omega)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (1/2:ℝ)^(60*n) ≤ (1/2)^(n/2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (add_le_add h1 (add_le_add (mul_le_mul (by exact_mod_cast hq : (q:ℝ) ≤ 2^m)
    h2 (by positivity) (by positivity)) h3)).trans ?_
  calc
    _ ≤ 2^(m+2)*(1/2:ℝ)^(n/2) := by
      rw [pow_add]
      linarith only [show (0:ℝ) ≤ (1/2)^(n/2) by positivity,
        le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ (1/2)^(n/2))
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m))]
    _ ≤ _ := by
      rw [_root_.one_div_pow,_root_.one_div_pow,← div_eq_mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      have := w.reserve
      have := w.hundred
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end Range

variable [NeZero q]

theorem fan_tail [Nonempty I] (w : Range (Fintype.card I) l u m) (hq : q ≤ 2^m)
    {r : ℝ} (hr : 40000*r ≤ (mesh l u:ℝ)^2)
    (T : Matrix I I (ZMod q)) (z : I → ZMod q) (J : Finset I) (hj : (#J:ℝ) ≤ r) :
    prob (LargeFan T z J r) ≤ (1/2:ℝ)^(Fintype.card I/4) := by
  refine (prob_mono (fun A h => large_split w hq hj h)).trans ?_
  exact ((prob_or_le _ _).trans (add_le_add norm_tail
    ((prob_or_le _ _).trans (add_le_add (sparse_prob q (NeZero.ne q) T z)
      (tiny_prob w hr T z))))).trans (w.total hq)

end Bernoulli.Arc
