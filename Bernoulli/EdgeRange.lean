module

public import Bernoulli.CubeTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters for the final range of large column counts
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

set_option exponentiation.threshold 400

def boost : ℕ := 10^360
def high : ℕ := boost^16 + 2
def ceiling (b : Bool) : ℝ := if b then 1 else 0.63
def offset (b : Bool) : ℕ := if b then high else 0

theorem boost_real : (boost:ℝ) = 10^360 := by norm_num [boost]
theorem boost_start : start ≤ boost := by
  exact Nat.pow_le_pow_right (by decide : (0:ℕ)<10) (by decide : (20:ℕ) ≤ 360)
theorem boost_pos : 0 < boost := start_pos.trans_le boost_start
theorem boost_big : (10^20:ℝ) ≤ boost := by exact_mod_cast boost_start

theorem ceiling_bounds (b : Bool) : 0.63 ≤ ceiling b ∧ ceiling b ≤ 1 := by
  cases b <;> norm_num [ceiling]

structure Range (n l u : ℕ) : Prop where
  window : Window n l u
  large : 10^10 * (high+1) * boost ≤ u
  scales : ∀ m : ℕ, m ≤ n → n ≤ 2*m →
    Cube.Scale m (digits m) (digits (digits m)) ∧
    10^10 * (high+1) * boost ≤ digits (digits m)

theorem range_eventual : ∀ᶠ n in atTop, Range n (digits n) (digits (digits n)) := by
  have ht := (digits_tendsto.comp digits_tendsto).eventually
    (eventually_ge_atTop (10^10 * (high+1) * boost))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cube.scale_eventual.and ht)
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  exact ⟨(hN n (by omega)).1.window,(hN n (by omega)).2,fun m _ hm => hN m (by omega)⟩

namespace Range

variable (w : Range n l u)
include w

theorem big : 10^10*((high:ℝ)+1)*boost ≤ u := by exact_mod_cast w.large

theorem boost_le : boost ≤ u := le_trans (Nat.le_mul_of_pos_left boost (by positivity)) w.large

theorem high_le : high+1 ≤ u := by
  have hp := boost_pos
  exact (Nat.le_mul_of_pos_left _ (by decide : (0:ℕ) < 10^10)).trans
    ((Nat.le_mul_of_pos_right _ hp).trans w.large)

theorem u_le_root : u ≤ root l := by
  have hu : (u:ℝ) ≤ root l := by
    linarith only [Size.root_cost w.window,Size.largel w.window,Nat.cast_nonneg (α := ℝ) u]
  exact_mod_cast hu

theorem root_ge : boost ≤ root l := w.boost_le.trans w.u_le_root

theorem band : Band n l u boost := ⟨w.window,boost_start,w.root_ge⟩

theorem near_size (hm : m ≤ n) (hs : n ≤ 2*m) :
    log (m:ℝ) ≤ l := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (w.scales m hm hs).1.np
  exact (log_le_log hp ((Nat.cast_le.mpr hm).trans (by linarith))).trans w.window.log_upper

end Range

end Edge

end Bernoulli.Profile
