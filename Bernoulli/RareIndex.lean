module

public import Bernoulli.QueryScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform exceptional probability for large missing cyclic indices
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

def IndexFailure (n u : ℕ) (c : Fin r → ℤ) (A : Sample (Fin r)) (x : Fin r → Bool) :=
  BitSingular A ∨ limit n u < cyclicIndex A (intCol x+c)

namespace Zone
variable (wz : Zone n l u)
include wz

theorem exponent_minor (hr : n ≤ 8*r) (hr' : r ≤ n) :
    3 * (digits r:ℝ) * band r u 32 ≤ log (limit n u) := by
  have hh := mul_le_mul ((Nat.cast_le (α := ℝ)).mpr (wz.minor_size hr hr').1 |>.trans
    wz.base.mid_real) (band_mono (i := 32) (u := u) hr') (band_pos _ _ _) (by positivity)
  rw [mul_comm ((2:ℝ)^u),band_gap n u 31] at hh
  linarith only [wz.log_limit,hh,band_pos n u 31]

theorem decay_minor (hr : n ≤ 8*r) (i : ℕ) :
    1000 * band n u (i+1) ≤ band r u i := by
  have he : band n u i ≤ 8 * band r u i := by
    unfold band floorCost
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  linarith only [wz.band_step i,he,band_pos n u (i+1)]

theorem rare_index (hr : n ≤ 8*r) (hr' : r ≤ n) (c : Fin r → ℤ) :
    mean (fun A => prob (IndexFailure n u c A)) ≤ exp (-band n u 33) := by
  obtain ⟨hc,ha⟩ := index_rates r u
  have hu := index_bad (wz.query_band hr hr') (wz.safe r hr) hc ha c
  rw [query_length] at hu
  refine (mean_mono ?_).trans (hu.trans ?_)
  · intro A
    apply prob_mono
    intro x hx
    rcases hx with h | h
    · exact Or.inl h
    exact Or.inr ((wz.exponent_minor hr hr').trans (log_le_log
      (Nat.cast_pos.mpr (by have := wz.limit_large; omega)) (Nat.cast_le.mpr h.le)))
  · have he : (4:ℝ) ≤ exp (band n u 33) := by
      linarith only [add_one_le_exp (band n u 33),wz.big_band (i := 33) (by decide)]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [wz.decay_minor hr 32,band_pos n u 33]

end Zone

end Bernoulli.Frame
