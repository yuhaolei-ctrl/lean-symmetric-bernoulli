module

public import Bernoulli.EligibleTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common parameters for many different minor sizes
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

set_option exponentiation.threshold 3000

variable {i b r D : ℕ}

def slots (n u i : ℕ) := n / 2^(i*u)
noncomputable def band (n u i : ℕ) := floorCost n (i*u)

structure Zone (n l u : ℕ) : Prop where
  base : Window n l u
  deep : Window n l (100*u)
  ample : 2000 ≤ u
  safe : ∀ r, n ≤ 8*r → Safe r

theorem zone_eventual (hd : 1 ≤ D) :
    ∀ᶠ n in atTop, Zone n (digits n) (D*digits (digits n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp safe_eventual
  have hu := (digits_tendsto.comp digits_tendsto).eventually (eventually_ge_atTop 2000)
  filter_upwards [window_eventual hd,window_eventual (by omega : 1 ≤ 100*D),hu,
    eventually_ge_atTop (8*N)] with n hw he ha hn
  rw [Nat.mul_assoc] at he
  exact ⟨hw,he,ha.trans (Nat.le_mul_of_pos_left _ hd),fun r hr => hN r (by omega)⟩

theorem band_pos (n u i : ℕ) : 0 ≤ band n u i := by unfold band; exact floor_nonneg _ _

theorem slots_le (n u i : ℕ) : (slots n u i:ℝ) ≤ band n u i := by
  rw [band,floorCost,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self n (2^(i*u))

theorem band_lt (n u i : ℕ) : band n u i < (slots n u i:ℝ)+1 := by
  rw [band,floorCost,div_lt_iff₀ (by positivity)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(i*u))).mp
    (Nat.lt_succ_self (slots n u i))

theorem slots_gap (n u i : ℕ) : slots n u (i+1) * 2^u ≤ slots n u i := by
  rw [slots,slots,Nat.add_mul,one_mul,pow_add,← Nat.div_div_eq_div_mul]
  exact Nat.div_mul_le_self _ _

theorem band_gap (n u i : ℕ) : band n u (i+1) * 2^u = band n u i := by
  rw [band,band,floorCost,floorCost,Nat.add_mul,one_mul,pow_add,← div_div]
  field_simp

namespace Zone
variable (w : Zone n l u)
include w

theorem large : 2^(20000*u) ≤ n := by
  have h := w.deep.large
  rwa [← Nat.mul_assoc] at h

theorem power : 10^400 ≤ 2^u := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) w.ample
  exact le_trans (by decide : 10^400 ≤ 2^2000) he

theorem room (hi : i ≤ 19000) : 2^u ≤ slots n u i := by
  rw [slots,Nat.le_div_iff_mul_le (by positivity),← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by nlinarith : u+i*u ≤ 20000*u)).trans w.large

theorem space (hi : i ≤ 19000) : (2:ℝ)^u ≤ band n u i :=
  (by exact_mod_cast w.room hi : (2:ℝ)^u ≤ slots n u i).trans (slots_le _ _ _)

end Zone

end Bernoulli.Frame
