module

public import Bernoulli.RareDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closure rules for probabilities below the exceptional-core cutoff
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}
open Bernoulli.Frame Exchange
set_option exponentiation.threshold 3000

noncomputable def massScale (n : ℕ) := band n (level n) 1

def Small (f : ℕ → ℝ) := ∀ j : ℕ, ∀ᶠ n in atTop, f n ≤ exp (-(j*massScale n))

variable {F G : ℕ → ℝ} {c : ℝ}

theorem massScale_nonneg (n : ℕ) : 0 ≤ massScale n := band_pos _ _ _

theorem level_tendsto : Tendsto level atTop atTop := by
  have h : Tendsto heights atTop atTop := digits_tendsto.comp digits_tendsto
  refine tendsto_atTop_mono ?_ h
  intro n
  rw [level]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem pow_scaled (f : ℕ → ℕ) (h : Tendsto f atTop atTop) (hc : 0 < c) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (j:ℝ)*((n:ℝ)/2^f n) ≤ c*n := by
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp h).eventually
    (eventually_ge_atTop ((j:ℝ)/c))
  filter_upwards [ht] with n hn
  change (j:ℝ)/c ≤ 2^f n at hn
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hc] at hn
  exact (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans_eq (by ring)

theorem massScale_sublinear (hc : 0 < c) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, j*massScale n ≤ c*n := by
  simpa only [massScale,band,floorCost,one_mul] using pow_scaled level level_tendsto hc j

theorem Small.of_exp (hc : 0 < c) (h : ∀ᶠ n in atTop, F n ≤ exp (-(c*n))) :
    Small F := by
  intro j
  filter_upwards [h,massScale_sublinear hc j] with n hf hn
  exact hf.trans (exp_le_exp.mpr (neg_le_neg hn))

theorem Small.weaken (h : Small G) (hf : ∀ᶠ n in atTop, F n ≤ G n) : Small F := by
  intro j
  filter_upwards [hf,h j] with n he hh
  exact he.trans hh

theorem Small.add (h : Small F) (g : Small G) : Small (fun n => F n + G n) := by
  intro j
  filter_upwards [h (j+1),g (j+1),zone_level] with n hf hg w
  have ht : (2:ℝ) ≤ exp (massScale n) := by
    unfold massScale
    linarith only [w.big_band (i := 1) (by decide),add_one_le_exp (band n (level n) 1)]
  refine (add_le_add hf hg).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [← exp_add,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (congrArg exp (by ring))

theorem Small.cut (h : Small F) : ∀ᶠ n in atTop, F n ≤ cutoff n := by
  simpa only [Nat.cast_ofNat,massScale,cutoff] using h 3

end Bernoulli.Transfer
