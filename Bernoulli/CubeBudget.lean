module

public import Bernoulli.ScreenCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the costs of the net, the mask and all the equations
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

namespace Scale

variable (w : Scale n l u)
include w

theorem slots_large : 1 ≤ (slots n l u:ℝ) := by
  have hp : 0 < slots n l u := by
    by_contra! h
    have he := w.slot_bound.2
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at he
    linarith only [he,w.hn]
  exact_mod_cast hp

theorem seed_cost : (seeds n u:ℝ) ≤ 2*l*slots n l u := by
  have hp := w.up
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(u:ℝ)^4 by positivity)
  have ht := pow_le_pow_right₀ w.window.u_real (show (4:ℕ) ≤ 5 by decide)
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (seeds n u)),
    w.seeds_bounds.1,w.slot_bound.2]

theorem large_product : 1 ≤ (l:ℝ)*slots n l u :=
  one_le_mul_of_one_le_of_one_le (Profile.Size.positive w.window) w.slots_large

theorem row_cost {J : Finset (Fin n)} (hj : 10^10*(#J:ℝ) ≤ n) :
    (8 / (Freq l:ℝ)^slots n l u)^#(Jᶜ) ≤
      exp ((2000*l - log (Freq l)) * n * slots n l u) := by
  have hp := freq_pos l
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_div (by norm_num) (by positivity),log_pow,
    card_compl,Fintype.card_fin,Nat.cast_sub ((card_le_univ J).trans_eq (Fintype.card_fin _))]
  have hs := Nat.cast_le (α := ℝ) |>.mpr ((card_le_univ J).trans_eq (Fintype.card_fin _))
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8))
    (sub_nonneg.mpr hs)
  have h2 := mul_le_mul_of_nonneg_right (freq_log l)
    (show 0 ≤ (#J:ℝ)*slots n l u by positivity)
  have h3 := mul_le_mul_of_nonneg_right hj (show 0 ≤ (l:ℝ)*slots n l u by positivity)
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left w.large_product (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) (#J)]

theorem total_cost :
    (Fintype.card (Seed n u):ℝ) * ((Fintype.card (Finset (Fin n)):ℝ) *
      exp (-8000*l*n*slots n l u)) ≤ exp (-10*n) := by
  simp only [Seed,Fintype.card_fun,Fintype.card_fin,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow,log_pow]
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5))
    (show 0 ≤ (seeds n u:ℝ)*n by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left w.seed_cost (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left w.large_product (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

end Scale

end Bernoulli.Cube
