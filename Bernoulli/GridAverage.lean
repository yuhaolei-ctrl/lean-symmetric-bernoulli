module

public import Bernoulli.StableZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of the truncated arithmetic mass at subexponential indices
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

theorem estimated_eq {a s : ℕ} {δ : ℝ} (h : Stable M k a n δ) (hs : 2*a+4 ≤ s)
    (hk : (s:ℝ) ≤ 2^k) (he : n = a+s) :
    ∃ P : Sample (Fin n) → Prop, prob (fun B => ¬ P B) ≤ s * δ ∧
      ∀ p : ℕ, p.Prime → mean (fun B => ind (P B) * moment p M 0 (intBits B)) ≤
        8*exp 17 := by
  subst n
  exact estimated_chain h hs hk

namespace Zone
variable (w : Zone n l u)
include w

theorem band_log (hi : i ≤ 19000) : log ((n:ℝ)+1) ≤ band n u i :=
  w.base.log_upper.trans (w.base.mid_real.trans (w.space hi))

theorem big_band (hi : i ≤ 19000) : (1000000000:ℝ) ≤ band n u i :=
  (by exact_mod_cast w.tiny : (1000000000:ℝ) ≤ 2^u).trans (w.space hi)

theorem band_step (i : ℕ) : 1000000000 * band n u (i+1) ≤ band n u i := by
  rw [← band_gap n u i,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast w.tiny) (band_pos _ _ _)

theorem absorb (hi : i+1 ≤ 19000) :
    (n:ℝ)* (3*exp (-band n u i)) ≤ exp (-band n u (i+1)) := by
  have he : ((n:ℝ)+1)^3 ≤ exp (3*band n u (i+1)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    norm_num
    linarith only [w.band_log hi]
  have hn : (n:ℝ)*3 ≤ ((n:ℝ)+1)^3 := by
    nlinarith only [sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hn.trans he) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [w.band_step i,band_pos n u (i+1)]

theorem grid_average :
    ∃ P : Sample (Fin n) → Prop, prob (fun B => ¬ P B) ≤ exp (-band n u 23) ∧
      ∀ p : ℕ, p.Prime → mean (fun B => ind (P B) *
        moment p (cutoff n u) 0 (intBits B)) ≤ 8*exp 17 := by
  have h : l ≤ slots n u 20 := w.base.mid.trans (w.room (by decide))
  have hs : n - n/4 ≤ 2^slots n u 20 := (Nat.sub_le n _).trans
    (w.base.hi.le.trans (Nat.pow_le_pow_right (by decide) h))
  have hn : 16 ≤ n := (by have := w.tiny; omega : 16 ≤ 2^u).trans
    ((w.room (i := 20) (by decide)).trans (Nat.div_le_self _ _))
  obtain ⟨P,hP,hQ⟩ := estimated_eq w.stable (s := n-n/4) (by omega)
    (by exact_mod_cast hs) (by omega)
  exact ⟨P,hP.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n (n/4)))
    (by positivity)).trans (w.absorb (i := 22) (by decide))),hQ⟩

end Zone

end Bernoulli.Frame
