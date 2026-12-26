module

public import Bernoulli.RootSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A submultiplicative weight detecting indices divisible by a prime
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Real

variable {p M t h m j : ℕ}

noncomputable def mark (p t : ℕ) : ℝ := if p ∣ t then (p:ℝ)^2 else 0

noncomputable def boost (p t : ℕ) : ℝ := √(t:ℝ) + mark p t

theorem mark_pos (p t : ℕ) : 0 ≤ mark p t := by unfold mark; split <;> positivity

theorem boost_root (p t : ℕ) : √(t:ℝ) ≤ boost p t := le_add_of_nonneg_right (mark_pos p t)

theorem boost_pos (p t : ℕ) : 0 ≤ boost p t := (sqrt_nonneg _).trans (boost_root p t)

theorem boost_one (hp : p.Prime) : boost p 1 = 1 := by
  simp [boost,mark,hp.not_dvd_one]

theorem root_ge (ht : 1 ≤ t) : 1 ≤ √(t:ℝ) := by
  simpa using sqrt_le_sqrt (by exact_mod_cast ht : (1:ℝ) ≤ t)

theorem boost_mul (hp : p.Prime) (hh : 1 ≤ h) (ht : 1 ≤ t) :
    boost p (h*t) ≤ boost p h * boost p t := by
  have hu : mark p (h*t) ≤ mark p h + mark p t := by
    by_cases hd : p ∣ h*t
    · rcases hp.dvd_mul.mp hd with ha | hb
      · exact (show mark p (h*t) = mark p h by simp [mark,hd,ha]).trans_le
          (le_add_of_nonneg_right (mark_pos _ _))
      exact (show mark p (h*t) = mark p t by simp [mark,hd,hb]).trans_le
        (le_add_of_nonneg_left (mark_pos _ _))
    rw [mark,ite_eq_right hd]
    exact add_nonneg (mark_pos _ _) (mark_pos _ _)
  rw [boost,boost,boost,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  nlinarith only [hu,
    mul_le_mul_of_nonneg_left (root_ge hh) (mark_pos p t),
    mul_le_mul_of_nonneg_left (root_ge ht) (mark_pos p h),
    mul_nonneg (mark_pos p h) (mark_pos p t)]

theorem boost_le (ht : 1 ≤ t) : boost p t ≤ 2*(t:ℝ)^2 := by
  have hu : mark p t ≤ (t:ℝ)^2 := by
    unfold mark
    split
    next h =>
      have hle : (p:ℝ) ≤ t := by exact_mod_cast Nat.le_of_dvd ht h
      exact pow_le_pow_left₀ (by positivity) hle _
    positivity
  have hx : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold boost
  nlinarith [sq_sqrt (Nat.cast_nonneg t : (0:ℝ) ≤ t),sq_nonneg (√(t:ℝ)-1)]

end Bernoulli.Frame
