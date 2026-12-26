module

public import Bernoulli.RegularCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling one row when the principal minor is allowed to be singular
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

open Matrix Sum

theorem prepared_mean (w : Range n l u) (hj : offset b ≤ j)
    (ha : Prepared q n l u j A) (a : Bool) :
    mean (fun x => pay b n l (W (nullGroup q (border A (pack a x))) (j+1))) ≤
      pay b n l (W (nullGroup q A) (j+2)) * exp (1 + fee n l u (capacity n (j-1))) := by
  obtain ⟨v,hv,he',hc⟩ := ha
  apply pay_mean w hj hc (W_nonneg _ _)
  intro x
  have hs : (binary (ZMod q) A)ᵀ = binary (ZMod q) A := by
    ext i l
    exact binary_symm A l i
  have he : binary (ZMod q) (border A (pack a x)) =
      augment (binary (ZMod q) A) (wordVec (ZMod q) x) (pick 1 a) := by
    ext i l
    rcases i with ⟨⟨⟩⟩ | i <;> rcases l with ⟨⟨⟩⟩ | l <;> rfl
  unfold nullGroup at hv he' ⊢
  rw [he]
  simp only [Hit,← word_dot]
  have hh := step (modular_step (binary (ZMod q) A) (wordVec (ZMod q) x) (pick 1 a))
    (border_pairing hs _ _) hv he'
  rwa [← he'] at hh



open scoped Classical

variable {C : Sample (Fin (m+1))}

noncomputable def value (b : Bool) (q : ℕ) [NeZero q] (n l j : ℕ) (C : Sample (Fin (m+1))) :=
  if Tracked j C then pay b n l (W (nullGroup q C) (j+1)) else 1

noncomputable def chargeAt (b : Bool) (q : ℕ) [NeZero q] (n l j : ℕ)
    (B : Sample (Unit ⊕ Fin (m+1))) :=
  if Tracked (j+1) (core B) ∧ (j = 0 → ¬BitSingular (core B)) then
    pay b n l (W (nullGroup q B) (j+1)) else 1

theorem value_one (b : Bool) (q : ℕ) [NeZero q] (n l j : ℕ) (C : Sample (Fin (m+1))) :
    1 ≤ value b q n l j C := by
  unfold value
  split
  · exact pay_one (W_nonneg _ _) _ _ _
  · exact le_rfl

theorem charge_one (b : Bool) (q : ℕ) [NeZero q] (n l j : ℕ)
    (B : Sample (Unit ⊕ Fin (m+1))) : 1 ≤ chargeAt b q n l j B := by
  unfold chargeAt
  split
  · exact pay_one (W_nonneg _ _) _ _ _
  · exact le_rfl

theorem charged_row (w : Range n l u) (hj : offset b ≤ j) (q : ℕ) [NeZero q]
    (C : Sample (Fin (m+1))) (a : Bool) :
    mean (fun x => chargeAt b q n l j (border C (pack a x))) ≤
      value b q n l (j+1) C * exp (1 + fee n l u (capacity n (j-1))) +
      exp n * ind (Unready q n l u j C) := by
  have hf : 1 ≤ exp (1 + fee n l u (capacity n (j-1))) :=
    one_le_exp (add_nonneg zero_le_one (fee_nonneg _ _ _ _))
  have he := one_le_mul_of_one_le_of_one_le (value_one b q n l (j+1) C) hf
  simp only [chargeAt,core_border]
  by_cases ht : Tracked (j+1) C ∧ (j = 0 → ¬BitSingular C)
  · simp only [ite_eq_left ht]
    by_cases ha : Prepared q n l u j C
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (ind_nonneg _))
      rw [value,ite_eq_left ht.1]
      exact prepared_mean w hj ha a
    rw [ind_of_true (show Unready q n l u j C from ⟨ht.1,ht.2,ha⟩),mul_one]
    exact le_add_of_nonneg_of_le (zero_le_one.trans he)
      ((mean_mono fun _ => pay_top _ _ _ _).trans (mean_const _).le)
  simp only [ite_eq_right ht,mean_const]
  exact le_add_of_le_of_nonneg he (mul_nonneg (exp_pos _).le (ind_nonneg _))

end Edge

end Bernoulli.Profile
