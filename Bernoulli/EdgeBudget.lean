module

public import Bernoulli.EdgePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A small total loss for the stronger profile moment
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

namespace Range

variable (w : Range n l u)
include w

theorem short : 100*(steps l+1) ≤ n := by
  have hr := Size.root_one w.window
  have hh : (10^30:ℝ)*(root l:ℝ)^12 ≤ n := by
    refine (mul_le_mul_of_nonneg_right (Size.root_floor w.window) (by positivity)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hr (by decide : (13:ℕ) ≤ 19)).trans (Size.root_low w.window)
  have ht : 100*((root l:ℝ)^12+1) ≤ n := by
    linarith only [hh,one_le_pow₀ hr (n := 12)]
  unfold steps
  exact_mod_cast ht

set_option exponentiation.threshold 400 in
theorem offset_short (b : Bool) : offset b ≤ steps l := by
  have hh := w.high_le.trans w.u_le_root
  have he : high ≤ steps l := (Nat.le_of_succ_le hh).trans (Nat.le_self_pow (by decide) _)
  cases b
  · exact Nat.zero_le _
  exact he

theorem local_bound :
    1 + (steps l:ℝ)*(4*l + 2*boost*length n (root l)) ≤ (n:ℝ)/1000 := by
  have hb : Band n l u (root l) := ⟨w.window,start_le w.window,le_rfl⟩
  have hr := Size.root_one w.window
  have he : (6000:ℝ) ≤ (root l:ℝ)^3 := by
    linarith only [Size.root_floor w.window,le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)]
  have hl : 1 + 4*l + 2*boost*length n (root l) ≤
      6*(root l:ℝ)*length n (root l) := by
    have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr w.root_ge)
      (length_nonneg n (root l))
    have hx := le_mul_of_one_le_left (length_nonneg n (root l)) hr
    linarith only [hb.long,Size.positive w.window,ht,hx]
  rw [steps,Nat.cast_pow]
  linarith only [one_le_pow₀ hr (n := 12),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (root l:ℝ)^12 by positivity),
    mul_le_mul_of_nonneg_right he (mul_nonneg
      (show 0 ≤ (root l:ℝ)^13 by positivity) (length_nonneg n (root l))),
    product_length hb.pos n]

theorem budget : 1 + fund n l u (steps l) ≤ (n:ℝ)/100 := by
  let L := 300*n*exp (-(10*(u:ℝ))) * log ((steps l:ℝ)+1)
  have hp : 0 ≤ L := mul_nonneg (by positivity) (log_nonneg (by simp))
  have ht : (1000:ℝ) ≤ ((2:ℝ)^u)^3 := by
    linarith only [le_self_pow₀ w.window.one (by decide : (3:ℕ) ≠ 0),w.window.base]
  have hh := (mul_le_mul_of_nonneg_left ht hp).trans (harmonic_cost w.window)
  rw [fund]
  unfold L at hh
  linarith only [hh,w.local_bound,Nat.cast_nonneg (α := ℝ) n]

end Range

end Edge

end Bernoulli.Profile
