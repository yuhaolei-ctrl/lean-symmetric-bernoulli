module

public import Bernoulli.OrderHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial resolution and the rank loss allowed in a relation
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

def Freq (l : ℕ) := 2^(10^13*l)
def resolution (l : ℕ) := 2^((10^13+4)*l)
def repeats (l : ℕ) := (resolution l)^4
def err (n l : ℕ) := n * repeats l * radius n
def limit (n l : ℕ) := Freq l + 2*err n l
noncomputable def height (n l u : ℕ) := (n:ℝ) * l / u

theorem freq_pos (l : ℕ) : 0 < Freq l := Nat.two_pow_pos _
theorem res_pos (l : ℕ) : 0 < resolution l := Nat.two_pow_pos _

theorem freq_log (l : ℕ) :
    log (Freq l) ≤ 10^13 * (l:ℝ) := by
  have he := log_power_upper (10^13*l)
  change log (Freq l) ≤ _ at he
  push_cast at he
  linarith only [he]

namespace Scale

variable (w : Scale n l u)
include w

theorem limit_bound : limit n l ≤ 2^(10^15*l) := by
  have hn := w.window.hi.le
  have hl := w.lp
  have hr : radius n ≤ 2^(4 + l*3) := by
    rw [pow_add,pow_mul,radius]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3)
  have he : err n l ≤ 2^(l + (10^13+4)*l*4 + (4+l*3)) := by
    rw [pow_add, pow_add, pow_mul 2 ((10^13+4)*l) 4]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) hr
  have h1 : Freq l ≤ 2^(10^15*l-2) :=
    Nat.pow_le_pow_right (by decide) (by omega : 10^13*l ≤ _)
  have h2 := he.trans (Nat.pow_le_pow_right (by decide)
    (by omega : l + (10^13+4)*l*4 + (4+l*3) ≤ 10^15*l-2))
  have h3 : 2^(10^15*l) = 2^(10^15*l-2)*4 := by
    calc
      _ = 2^((10^15*l-2)+2) := by congr 1; omega
      _ = _ := pow_add _ _ _
  unfold limit
  omega

theorem norm_cost {x : Fin n → ℤ} (h : ∀ i, |x i| ≤ ((n * limit n l:ℕ):ℤ)) :
    lengthSq x ≤ exp (10^17 * l) := by
  have hh : n*limit n l ≤ 2^(l+10^15*l) := by
    rw [pow_add]
    exact Nat.mul_le_mul w.window.hi.le w.limit_bound
  have he : (n:ℝ) * ((n*limit n l:ℕ):ℝ)^2 ≤ ((2^(l+(l+10^15*l)*2):ℕ):ℝ) := by
    exact_mod_cast (show n*(n*limit n l)^2 ≤ 2^(l+(l+10^15*l)*2) by
      rw [pow_add,pow_mul 2 (l+10^15*l) 2]
      exact Nat.mul_le_mul w.window.hi.le (Nat.pow_le_pow_left hh _))
  refine (box_sq h).trans (he.trans ?_)
  rw [← log_le_iff_le_exp (by positivity)]
  refine (log_power_upper _).trans ?_
  push_cast
  linarith only [w.hl]

theorem height_lower : 10^20 * (l:ℝ) ≤ height n l u := by
  have ht := w.up
  rw [height,le_div_iff₀ (by positivity)]
  have hu := pow_le_pow_right₀ w.window.u_real (show (2:ℕ) ≤ 32 by decide)
  have hh : 10^20 * (u:ℝ) ≤ n := by
    linarith only [mul_le_mul_of_nonneg_right w.hu (Nat.cast_nonneg (α := ℝ) u),
      w.ln',hu,w.gap,w.hu]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) l)]

end Scale

end Bernoulli.Cube
