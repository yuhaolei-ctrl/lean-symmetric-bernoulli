module

public import Bernoulli.DivisorBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of the number of recent divisors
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

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

variable {x : I → Bool} {b : Bool}

variable {a r' L s g : ℕ}

def ManyNew (n u : ℕ) (B : Sample (Unit ⊕ Fin n)) :=
  limit n u ≤ #(recent (cutoff n u) (disc (core B)) (disc B))

theorem conditional_many (he : Eligible (intBits A) (cutoff n u) k) :
    (limit n u:ℝ) * mean (fun x => mean (fun b => ind (ManyNew n u (border A (pack b x))))) ≤
      4 * log ((cutoff n u:ℝ)+1) := by
  rw [← mean_const_mul]
  refine le_trans (mean_mono ?_) (divisor_mean he)
  intro x
  rw [← mean_const_mul]
  apply mean_mono
  intro b
  rw [ManyNew,core_border]
  by_cases h : limit n u ≤ #(recent (cutoff n u) (disc A) (disc (border A (pack b x))))
  · rw [ind_of_true h,mul_one]
    exact Nat.cast_le.mpr h
  rw [ind_of_false h,mul_zero]
  positivity

namespace Zone
variable (wz : Zone n l u)
include wz

omit wz in
theorem log_cutoff (n u : ℕ) : log ((cutoff n u:ℝ)+1) ≤ (n:ℝ)+1 := by
  have he : (cutoff n u:ℝ)+1 ≤ 2^((slots n u 21)+1) := by
    rw [cutoff,pow_succ,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := slots n u 21)]
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_pow]
  apply le_trans (mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9] :
    log 2 ≤ 1))
  exact_mod_cast Nat.succ_le_succ (show slots n u 21 ≤ n from Nat.div_le_self _ _)

theorem cutoff_rate :
    4 * log ((cutoff n u:ℝ)+1) ≤ limit n u * exp (-band n u 31) := by
  refine (mul_le_mul_of_nonneg_left (log_cutoff n u) (by norm_num)).trans ?_
  have hl : (0:ℝ) < limit n u := Nat.cast_pos.mpr (by have := wz.limit_large; omega)
  rw [← log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),log_exp]
  linarith only [wz.log_limit,wz.band_log (i := 31) (by decide),wz.big_band (i := 31) (by decide),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem few_new : prob (ManyNew n u) ≤ 4 * exp (-band n u 31) := by
  let E := fun A : Sample (Fin n) => Eligible (intBits A) (cutoff n u) (slots n u 20)
  have hh (A : Sample (Fin n)) :
      mean (fun x => mean (fun b => ind (ManyNew n u (border A (pack b x))))) ≤
        ind (¬ E A) + exp (-band n u 31) := by
    by_cases he : E A
    · rw [ind_of_false (not_not.mpr he),zero_add]
      exact (mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr
        (by have := wz.limit_large; omega : 0 < limit n u))).mp
          ((conditional_many he).trans wz.cutoff_rate)
    rw [ind_of_true he]
    refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
    refine (mean_mono ?_).trans_eq (mean_const _)
    intro x
    rw [← prob_eq_mean]
    exact prob_le_one _
  rw [prob_eq_mean,mean_border]
  refine (mean_mono hh).trans ?_
  rw [mean_add,← prob_eq_mean,mean_const]
  have hc : prob (fun A => ¬ E A) ≤ 3*exp (-band n u 22) := wz.eligible
  linarith only [hc,exp_le_exp.mpr (neg_le_neg (band_anti (n := n) (u := u)
    (by decide : 22 ≤ 31)))]

end Zone

end Bernoulli.Frame
