module

public import Bernoulli.DivisorPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A polynomial cutoff for the number of extensions
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

def root (l : ℕ) := 2^(l / 20)

namespace Size

variable {n l u : ℕ} (w : Window n l u)
include w

theorem root_power : (root l:ℝ)^20 ≤ 2*n := by
  have ht : (root l)^20 ≤ 2*n := by
    rw [root,← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)) w.lo
  exact_mod_cast ht

theorem root_big : ((2:ℝ)^u)^200 ≤ root l := by
  rw [← pow_mul,mul_comm u]
  have h := w.linear
  exact_mod_cast (show 2^(200*u) ≤ root l from
    Nat.pow_le_pow_right (by decide) (by omega))

theorem root_floor : (10^30:ℝ) ≤ root l := by
  linarith only [w.base,(le_self_pow₀ w.one (by decide : (200:ℕ) ≠ 0)),root_big w]

theorem root_one : 1 ≤ (root l:ℝ) := by linarith only [root_floor w]

theorem root_log : (l:ℝ) ≤ 100 * log (root l) := by
  have ht := w.linear
  have hu := w.small
  have hh : l ≤ 50 * (l/20) := by omega
  have he := log_power_lower (l/20)
  change _ ≤ 2 * log (root l) at he
  have hv : (l:ℝ) ≤ 50 * ((l/20:ℕ):ℝ) := by exact_mod_cast hh
  linarith only [hv,he]

theorem root_cost : (10^15:ℝ)*l ≤ root l := by
  have hh : (10^15:ℝ)*l ≤ (2^u)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [w.base]) w.mid_real (Nat.cast_nonneg _) (by positivity)
  exact hh.trans ((pow_le_pow_right₀ w.one (by decide : 2 ≤ (200:ℕ))).trans (root_big w))

theorem root_low : (root l:ℝ)^19 ≤ n := by
  have hh := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ root l by linarith only [root_floor w])
    (by positivity : 0 ≤ (root l:ℝ)^19)
  linarith only [hh,root_power w]

theorem largel : (10^70:ℝ)*u ≤ l := by exact_mod_cast w.linear

theorem positive : 1 ≤ (l:ℝ) := by linarith only [largel w,w.u_real]

theorem npos : 1 ≤ (n:ℝ) :=
  le_trans (one_le_pow₀ (root_one w)) (root_low w)

theorem path_short : 2*root l^12 ≤ n := by
  have hh := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ root l by linarith only [root_floor w])
    (by positivity : 0 ≤ (root l:ℝ)^12)
  have hp := pow_le_pow_right₀ (root_one w) (by decide : (13:ℕ) ≤ 19)
  have ht : 2*(root l:ℝ)^12 ≤ n := by linarith only [hh,hp,root_low w]
  exact_mod_cast ht

theorem log_small {m : ℕ} (hm : m ≤ n) : log (2*(m:ℝ)^2+1) ≤ 4*l := by
  have hh : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have h1 := npos w
  have hb : 2*(m:ℝ)^2+1 ≤ ((n:ℝ)+1)^4 := by
    have h2 := pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)+1) (by decide : (3:ℕ) ≤ 4)
    nlinarith only [h2,pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2,
      (by positivity : 0 ≤ (n:ℝ)^3),Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
  have he := log_le_log (by positivity) hb
  rw [log_pow] at he
  push_cast at he
  linarith only [he,w.log_upper]

end Size

end Bernoulli.Profile
