module

public import Bernoulli.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform means and double counting

We use the finite sums directly, so all identities are exact even at
exponentially small probabilities.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {Ω Ω' I : Type}

/-- Finite uniform average. -/
noncomputable def mean [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Nat.card Ω : ℝ)

/-- A real-valued indicator. -/
noncomputable def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

@[simp] theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
@[simp] theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> simp

theorem sum_ind [Fintype Ω] (P : Ω → Prop) :
    ∑ x, ind (P x) = (Nat.card (Subtype P) : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [ind]

theorem prob_eq_mean [Fintype Ω] (P : Ω → Prop) :
    prob P = mean (fun x => ind (P x)) := by rw [mean, sum_ind, prob]

theorem mean_nonneg [Fintype Ω] {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

theorem mean_mono [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem mean_add [Fintype Ω] (f g : Ω → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean, sum_add_distrib, add_div, mean, mean]

theorem mean_const_mul [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  rw [mean, ← Finset.mul_sum, mean, mul_div_assoc]

theorem mean_sum [Fintype Ω] [Fintype I] (f : I → Ω → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  rw [mean, sum_comm]
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]

theorem mean_const [Fintype Ω] [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω => c) = c := by
  have h : 0 < (Nat.card Ω : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [mean, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_div_cancel_left₀ _ h.ne'

theorem mean_equiv [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {f : Ω → ℝ} {g : Ω' → ℝ}
    (h : ∀ x, f x = g (e x)) : mean f = mean g := by
  rw [mean, mean, Nat.card_congr e, Fintype.sum_equiv e f g h]

theorem prob_prod [Fintype Ω] [Fintype Ω'] (P : Ω → Ω' → Prop) :
    prob (fun x : Ω × Ω' => P x.1 x.2) = mean (fun x => prob (P x)) := by
  rw [prob_eq_mean, mean, Fintype.sum_prod_type, Nat.card_prod, Nat.cast_mul,
    mul_comm (Nat.card Ω : ℝ), ← div_div]
  simp only [mean, prob_eq_mean, div_eq_mul_inv, Finset.sum_mul]

theorem double_count [Fintype Ω] [Fintype I] (P : I → Ω → Prop) :
    mean (fun x => (Nat.card {i // P i x} : ℝ)) = ∑ i, prob (P i) := by
  simp only [← sum_ind, prob_eq_mean]
  exact mean_sum (fun i x => ind (P i x))

/-- A mass bound when each successful sample has at least `m` witnesses. -/
theorem prob_mul_le_sum [Fintype Ω] [Fintype I] (E : Ω → Prop) (P : I → Ω → Prop)
    (m : ℝ) (h : ∀ x, E x → m ≤ (Nat.card {i // P i x} : ℝ)) :
    m * prob E ≤ ∑ i, prob (P i) := by
  rw [← double_count, prob_eq_mean, ← mean_const_mul]
  apply mean_mono
  intro x
  by_cases he : E x
  · rw [ind_of_true he, mul_one]
    exact h x he
  · rw [ind_of_false he, mul_zero]
    positivity

end Bernoulli
