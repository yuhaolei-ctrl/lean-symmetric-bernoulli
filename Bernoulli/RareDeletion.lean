module

public import Bernoulli.TruncatedCharge
public import Bernoulli.ExchangeScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negligible joint cost for a core exception and a light singular completion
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

def level (n : ℕ) := 100000000 * heights n

noncomputable def cutoff (n : ℕ) := exp (-(3*band n (level n) 1))
noncomputable def tariff (n : ℕ) := exp (-band n (level n) 2)

theorem tariff_le (n : ℕ) : tariff n ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (band_pos _ _ _))

theorem zone_level :
    ∀ᶠ n in atTop, Zone n (digits n) (level n) :=
  zone_eventual (by decide : 1 ≤ 100000000)

theorem rare_charge :
    ∀ᶠ n in atTop, ∀ E : Sample (Fin n) → Prop,
      prob E ≤ cutoff n → charge E ≤ tariff n := by
  filter_upwards [zone_level,huge_weight] with n w hh E he
  have h1 : band n (level n) 1 = floorCost n (level n) := by simp [band]
  have h2 : exp (-0.05*n) ≤ exp (-band n (level n) 1) := by
    rw [exp_le_exp]
    linarith only [ZoneBounds.spare w,band_pos n (level n) 1]
  rw [cutoff,h1] at he
  have ht := charge_tail w.base (w.safe n (by omega)) hh he
  rw [← h1] at ht
  exact ht.trans ((by linarith only [h2,exp_pos (-band n (level n) 1)] :
    3*exp (-band n (level n) 1) + exp (-0.05*n) ≤
    1000000 * exp (-band n (level n) 1)).trans (w.absorb_const (i := 1) (by decide)))

theorem rare_deletion :
    ∀ᶠ n in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
      ∀ E : Sample I → Prop, prob E ≤ cutoff n →
        prob (OnSet E) ≤ (1/2:ℝ)^(n+1) * tariff n := by
  filter_upwards [rare_charge] with n hh I _ _ hn E he
  exact too_rare hh hn he

theorem rare_fault :
    ∀ᶠ n in atTop, ∀ E : Sample (Fin n) → Prop, prob E ≤ cutoff n →
      prob (Fault E) ≤ (1/2:ℝ)^(n+1) * tariff n := by
  filter_upwards [rare_charge] with n hh E he
  refine (fault_cost E).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (hh E he) (by positivity)

theorem first_two (hn : 2 ≤ n) :
    exp (-band n (100000*heights n) 37) ≤ cutoff (n+2) := by
  let u := 100000*heights n
  let k := level (n+2)
  have hm : Monotone digits := fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) _
  have hk : 37*u + 3 ≤ k := by
    unfold u k level heights
    have := hm (hm (show n ≤ n+2 by omega))
    have := digits_pos (digits n)
    omega
  rw [cutoff,exp_le_exp,neg_le_neg_iff]
  change 3*band (n+2) k 1 ≤ band n u 37
  rw [band,band,floorCost,floorCost,one_mul,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  have hp : (2:ℝ)^(37*u)*2^3 ≤ 2^k := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  have ha : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ 2^(37*u) by positivity),
    show (0:ℝ) ≤ 2^(37*u) by positivity]

end Bernoulli.Transfer
