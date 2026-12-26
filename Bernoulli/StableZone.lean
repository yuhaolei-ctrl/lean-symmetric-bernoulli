module

public import Bernoulli.MinorScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common failure estimate for a chain of principal minors
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

open Real

variable {l u : ℕ} {B : Sample I}

variable {z : ℝ} {v : ℕ}

open Filter

variable {i b r D : ℕ}

def cutoff (n u : ℕ) := 2^slots n u 21

namespace Zone
variable (w : Zone n l u)
include w
set_option exponentiation.threshold 3000

theorem cut_power : (cutoff n u)^8 ≤ 2^slots n u 20 := by
  rw [cutoff,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _
    (by have := w.tiny; omega : 8 ≤ 2^u)).trans (slots_gap n u 20))

theorem fit_ceiling (hr : n ≤ 8*r) : band n u 22 ≤ length r start := by
  have hd : 8 * (start:ℝ)^16 ≤ (2:ℝ)^(22*u) := by
    have he : 8 * start^16 ≤ 2^u := (by decide : 8 * start^16 ≤ 10^400).trans w.power
    exact_mod_cast he.trans (Nat.pow_le_pow_right (by decide) (by omega : u ≤ 22*u))
  have h := start_pos
  rw [band,floorCost,Profile.length,div_le_div_iff₀ (by positivity) (by positivity)]
  have hr' : (n:ℝ) ≤ 8*r := by exact_mod_cast hr
  refine (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (start:ℝ)^16)).trans ?_
  rw [mul_comm 8,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem fit_linear (hr : n ≤ 8*r) (hr' : r ≤ n) :
    2*(digits r:ℝ)*band n u 22 ≤ (slots n u 20:ℝ)/4 := by
  have he : (digits r:ℝ) ≤ 2^u := by exact_mod_cast ((w.minor_size hr hr').1.trans w.base.mid)
  have hb : (8:ℝ)*band n u 21 ≤ slots n u 20 := by
    have ht := band_lt n u 21
    have hy : 16 * slots n u 21 ≤ slots n u 20 :=
      by rw [mul_comm]; exact (Nat.mul_le_mul_left _ (by have := w.tiny; omega :
        16 ≤ 2^u)).trans (slots_gap n u 20)
    have hc : 1 ≤ slots n u 21 :=
      le_trans (by have := w.tiny; omega : 1 ≤ 2^u) (w.room (by decide))
    linarith only [ht,show 16 * (slots n u 21:ℝ) ≤ slots n u 20 by exact_mod_cast hy,
      show 1 ≤ (slots n u 21:ℝ) by exact_mod_cast hc]
  have ha := mul_le_mul_of_nonneg_left he (band_pos n u 22)
  rw [band_gap n u 21] at ha
  linarith only [hb,ha]

theorem stable : Stable (cutoff n u) (slots n u 20) (n/4) n (3 * exp (-band n u 22)) := by
  intro r hr hr'
  have hn : 8 ≤ n := (by have := w.tiny; omega : 8 ≤ 2^u).trans
    ((w.room (i := 20) (by decide)).trans (Nat.div_le_self _ _))
  have he : n ≤ 8*r := by omega
  refine eligible_tail (w.orbit_size he hr'.le) (w.minor_window he hr'.le
    (by decide : 1 ≤ 20) (by decide)) (w.safe _ he) (w.fit_ceiling he) ?_
      (w.fit_linear he hr'.le) w.cut_power
  rw [allowance,band,floorCost,← pow_mul]
  exact div_le_div₀ (by positivity) (Nat.cast_le.mpr hr'.le) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

end Zone

end Bernoulli.Frame
