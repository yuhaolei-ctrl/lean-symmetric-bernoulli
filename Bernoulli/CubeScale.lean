module

public import Bernoulli.BranchGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic parameters for the large-order character estimate
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Filter

variable {n l u : ℕ}

structure Scale (n l u : ℕ) : Prop where
  window : Window n l u
  huge : 10^70 ≤ u
  power : u^32 ≤ l

theorem scale_eventual : ∀ᶠ n : ℕ in atTop, Scale n (digits n) (digits (digits n)) := by
  filter_upwards [window_eventual (D := 1) le_rfl,
    (digits_tendsto.comp digits_tendsto).eventually (eventually_ge_atTop (10^70)),
    digits_tendsto.eventually (digits_poly 1 32)] with n hw hu hl
  rw [one_mul] at hw hl
  exact ⟨hw,hu,hl⟩

def seeds (n u : ℕ) := n / u^5
def level (u : ℕ) := 2^(u^6)
def target (n : ℕ) := n / 10^7
def tested (n : ℕ) := n / 10^8

namespace Scale

variable (w : Scale n l u)
include w

theorem hu : (10^70:ℝ) ≤ u := by exact_mod_cast w.huge

theorem up : 0 < u := lt_of_lt_of_le (by decide) w.huge

theorem gap : (u:ℝ)^32 ≤ l := by exact_mod_cast w.power

theorem pow {a : ℕ} (ha : a ≤ 32) : (u:ℝ)^a ≤ l :=
  (pow_le_pow_right₀ w.window.u_real ha).trans w.gap

theorem hl : (10^70:ℝ) ≤ l := by linarith only [Profile.Size.largel w.window,w.window.u_real]

theorem lp : 0 < l := Nat.pos_of_ne_zero (by intro h; have := w.hl; norm_num [h] at this)

theorem ln : (l:ℝ)^100 ≤ n := by
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) w.window.mid_real _).trans
    ((pow_le_pow_right₀ w.window.one (by decide : (100:ℕ) ≤ 200)).trans w.window.real_large)

theorem high {k : ℕ} (hk : k ≤ 100) : (l:ℝ)^k ≤ n :=
  (pow_le_pow_right₀ (Profile.Size.positive w.window) hk).trans w.ln

theorem hn : (10^70:ℝ) ≤ n := by
  have h := w.high (k := 1) (by decide)
  linarith only [h,w.hl]

theorem np : 0 < n := by
  have h := w.hn
  exact Nat.pos_of_ne_zero fun he => by norm_num [he] at h

theorem ul : (u:ℝ) ≤ l := by simpa using w.pow (a := 1) (by decide)

theorem ln' : (l:ℝ) ≤ n := by simpa using w.high (k := 1) (by decide)

theorem code : Window n l (u^8) := by
  have ht : u ≤ u^8 := Nat.le_self_pow (by decide) _
  refine ⟨w.window.lo,w.window.hi,w.window.small.trans ht,
    w.window.mid.trans (Nat.pow_le_pow_right (by decide) ht),?_⟩
  rw [← pow_mul]
  refine le_trans ?_ w.power
  have hh : 10^70 ≤ u^16 := w.huge.trans (Nat.le_self_pow (by decide) _)
  have he := Nat.mul_le_mul_right (u^16) hh
  rw [← pow_add] at he
  exact he

theorem seeds_bounds : (u:ℝ)^5 * seeds n u ≤ n ∧ (n:ℝ) ≤ 2*(u:ℝ)^5 * seeds n u := by
  refine ⟨by exact_mod_cast (Nat.mul_div_le n (u^5)),?_⟩
  have ht : 2*(u:ℝ)^5 ≤ n := by
    have ht := w.pow (a := 5) (by decide)
    nlinarith only [ht,w.high (k := 2) (by decide),w.hl]
  have hp : 0 < u^5 := pow_pos w.up _
  have he : n < (n/u^5+1)*u^5 := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hh : (n:ℝ) < (seeds n u + 1:ℝ)*(u:ℝ)^5 := by exact_mod_cast he
  linarith only [hh,ht]

omit w in
theorem level_lo (u : ℕ) : (u:ℝ)^6 ≤ 2*log (level u) := by
  have h := log_power_lower (u^6)
  simpa only [level,Nat.cast_pow] using h

omit w in
theorem level_hi (u : ℕ) : log (level u) ≤ (u:ℝ)^6 := by
  have h := log_power_upper (u^6)
  simpa only [level,Nat.cast_pow] using h

end Scale

end Bernoulli.Cube
