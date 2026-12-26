module

public import Bernoulli.InvertibleStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential room for fixed labels and reverse multiplicities
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
variable {i j : ℕ}

set_option exponentiation.threshold 3000
namespace ZoneBounds
variable (hz : Zone n l u)
include hz

theorem spare : 10^20 * band n u 1 ≤ (n:ℝ) := by
  rw [← show band n u 0 = (n:ℝ) by simp [band,Profile.floorCost],← band_gap n u 0,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    ((by decide : 10^20 ≤ 10^400).trans hz.power)) (band_pos _ _ _)

theorem reverse_loss :
    (1/2:ℝ)^(linearBits n) * expense n u ≤ exp (-band n u 1) := by
  have hn : (n:ℝ) ≤ 10^13 * (linearBits n:ℝ) := by
    have := hz.huge
    exact_mod_cast (show n ≤ 10^13 * linearBits n by unfold linearBits; omega)
  rw [← log_le_iff_le_exp (by unfold expense; positivity),expense,Real.log_mul (by positivity)
    (exp_pos _).ne',log_exp,log_pow,one_div,log_inv]
  linarith only [spare hz,hn,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (linearBits n)),band_pos n u 1]

theorem trouble_loss :
    (94/100:ℝ)^n ≤ exp (-band n u 1) := by
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  linarith only [spare hz,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 94/100)) (Nat.cast_nonneg (α := ℝ) n),
    band_pos n u 1]

theorem cheap_power (hi : i+1 ≤ 19000) (hj : j ≤ 1000000) :
    ((n:ℝ)+1)^j * exp (-band n u i) ≤ exp (-band n u (i+1)) := by
  rw [← log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (exp_pos _).ne',
    log_pow,log_exp]
  have he : (j:ℝ) * log ((n:ℝ)+1) ≤ 1000000 * band n u (i+1) :=
    mul_le_mul (by exact_mod_cast hj) (hz.band_log hi)
      (log_nonneg (by simp)) (by norm_num)
  linarith only [he,hz.band_step i,band_pos n u (i+1)]

theorem cloud_loss :
    prob (fun D : Sample (Fin n) => ¬ Cloud u l D) ≤ 2 * exp (-band n u 2) := by
  refine le_trans (prob_mono (fun D h => or_iff_not_imp_left.mpr (fun he => ⟨he,h⟩)))
    ((prob_or_le _ _).trans ((add_le_add (hz.safe n (by omega) n (by omega))
      (cloud_tail hz.base)).trans ?_))
  have h1 : exp (-(n:ℝ)/10^15) ≤ exp (-band n u 2) :=
    exp_le_exp.mpr (by
      linarith only [spare hz,band_pos n u 2,
        band_anti (n := n) (u := u) (by decide : 1 ≤ 2)])
  rw [two_mul]
  refine add_le_add h1 (le_trans ?_ (cheap_power hz (i := 1) (j := 3) (by decide) (by decide)))
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by have := hz.huge; omega : 1 ≤ n)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · nlinarith only [hn,sq_nonneg (n:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  have ht : (n:ℝ) ≤ ↑(n*u) := by
    exact_mod_cast Nat.le_mul_of_pos_right n (by have := hz.ample; omega : 0 < u)
  linarith only [spare hz,ht,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (n*u)),band_pos n u 1]

end ZoneBounds

end Bernoulli.Exchange
