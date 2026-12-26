module

public import Bernoulli.PartialRich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the two free modular outputs
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}

theorem absorb_rate (h : FieldRange q (linearBits n)) :
    (q:ℝ)^2 * ((9/20:ℝ)^(n+2) + (1/4:ℝ)^(n+2)) ≤ (47/100:ℝ)^n := by
  have hn : (q:ℝ)^2 ≤ ((101/100:ℝ)^2)^(n+2) := by
    rw [← pow_mul,mul_comm]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h.exponent 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold linearBits; omega)
  have hu : (1/4:ℝ)^(n+2) ≤ (9/20:ℝ)^(n+2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (mul_le_mul hn (add_le_add le_rfl hu) (by positivity) (by positivity)).trans ?_
  rw [mul_add,← mul_pow]
  have he := pow_le_pow_left₀ (by norm_num : 0 ≤ (101/100:ℝ)^2 * (9/20))
    (by norm_num : _ ≤ (47/100:ℝ)) (n+2)
  refine (add_le_add he he).trans ?_
  rw [pow_add]
  linarith only [show 0 ≤ (47/100:ℝ)^n by positivity]

theorem trouble_tail (hn : 68719476736 ≤ n) :
    prob (Trouble (I := Fin n) (linearBits n)) ≤ (47/100:ℝ)^n := by
  have hp : 0 < linearBits n := by unfold linearBits; omega
  obtain ⟨q,hq,h,_⟩ := field_exists hp
  have : Fact q.Prime := ⟨hq⟩
  have hc : Fintype.card (Twice (Fin n)) = n+2 := by
    simp [Twice]
    omega
  have ht := rich_tail (I := Fin n) h (by rw [hc]; have := seed_linear_ok hp; omega)
  rw [hc] at ht
  exact ht.trans (absorb_rate h)

def twoPack (u : Bool × Bool × (I → Bool)) := pack u.1 (pack u.2.1 u.2.2)

def unpackTwo (I : Type) : (Twice I → Bool) ≃ Bool × Bool × (I → Bool) where
  toFun u := (u right,u left,fun i => u (ordinary i))
  invFun := twoPack
  left_inv u := by funext i; rcases i with _|(_|i) <;> rfl
  right_inv _ := rfl

theorem mean_bits (f : Bool → ℝ) : mean f = (f false + f true)/2 := by
  simp [mean,Nat.card_eq_fintype_card,add_comm]

theorem fix_false {α : Type} [Fintype α] (P : Bool → α → Prop) :
    prob (P false) ≤ 2 * prob (fun x : Bool × α => P x.1 x.2) := by
  rw [prob_prod P,mean_bits]
  linarith only [prob_nonneg (P true)]

end Bernoulli.Exchange
