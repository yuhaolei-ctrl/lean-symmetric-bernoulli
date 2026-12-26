module

public import Bernoulli.ColumnIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibrating the index estimate at the common scale
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

def limit (n u : ℕ) := 2^slots n u 30

theorem band_anti {a b : ℕ} (h : a ≤ b) : band n u b ≤ band n u a := by
  unfold band floorCost
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h))

theorem slots_anti {a b : ℕ} (h : a ≤ b) : slots n u b ≤ slots n u a :=
  Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h))
    (by positivity)

theorem band_mono (h : r ≤ n) : band r u i ≤ band n u i :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity : (0:ℝ) ≤ 2^(i*u))

theorem query_length (n u : ℕ) : length n (2^(2*u)) = band n u 32 := by
  rw [Profile.length,band,floorCost,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,
    show 2*u*16 = 32*u by omega]

theorem index_rates (n u : ℕ) :
    n * exp (-(10*((20*u:ℕ):ℝ))) ≤ length n (2^(2*u)) ∧
    allowance n (20*u) ≤ length n (2^(2*u)) := by
  rw [query_length]
  constructor
  · rw [band,floorCost,exp_neg,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) u),Nat.cast_nonneg (α := ℝ) u]
  rw [allowance,← pow_mul,show 20*u*3=60*u by omega]
  exact band_anti (by decide : 32 ≤ 60)

namespace Zone
variable (wz : Zone n l u)
include wz

theorem limit_fit : limit n u * limit n u ≤ cutoff n u := by
  rw [limit,cutoff,← pow_add,← mul_two]
  exact Nat.pow_le_pow_right (by decide) (((Nat.mul_le_mul_left _
    (by have := wz.tiny; omega : 2 ≤ 2^u)).trans (slots_gap n u 29)).trans
      (slots_anti (by decide)))

theorem limit_large : 1 < limit n u := by
  have hh := wz.room (i := 30) (by decide)
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by have := wz.tiny; omega)

theorem log_limit : 100 * band n u 31 ≤ log (limit n u) := by
  unfold limit
  linarith only [log_power_lower (slots n u 30),band_lt n u 30,wz.band_step 30,
    wz.big_band (i := 31) (by decide)]

theorem query_band (hr : n ≤ 8*r) (hr' : r ≤ n) :
    Band r (digits r) (20*u) (2^(2*u)) := by
  have hw := wz.minor_window hr hr' (by decide : 1 ≤ 20) (by decide)
  refine ⟨hw,?_,?_⟩
  · exact ((by decide : start ≤ 10^400).trans wz.power).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hh := Size.root_big hw
  rw [← pow_mul] at hh
  exact (Nat.pow_le_pow_right (by decide) (by omega : 2*u ≤ 20*u*200)).trans
    (by exact_mod_cast hh)

end Zone

end Bernoulli.Frame
