module

public import Bernoulli.CornerAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging over a replaced column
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
abbrev Columns (n : ℕ) := Sample (Fin n) → (Fin n → Bool) → (Fin n → Bool) → Prop
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}

noncomputable def cost (H : Columns n) :=
  mean (fun B => mean (fun y => prob (H B y)))

theorem cost_nonneg (H : Columns n) : 0 ≤ cost H :=
  mean_nonneg fun _ => mean_nonneg fun _ => prob_nonneg _

theorem cost_mono (h : ∀ B y z, H B y z → H' B y z) : cost H ≤ cost H' :=
  mean_mono fun B => mean_mono fun y => prob_mono (h B y)

theorem cost_swap (H : Columns n) : cost (fun B x y => H B y x) = cost H := by
  unfold cost
  simp_rw [prob_eq_mean]
  exact congrArg mean (funext fun B => mean_comm (fun x y => ind (H B y x)))

theorem cost_or (H H' : Columns n) :
    cost (fun B x y => H B x y ∨ H' B x y) ≤ cost H + cost H' := by
  simp only [cost,← mean_add]
  exact mean_mono fun _ => mean_mono fun _ => prob_or_le _ _

theorem cost_exists (G : Ω → Columns n) (h : ∀ i, cost (G i) ≤ δ) :
    cost (fun B y z => ∃ i, G i B y z) ≤ (Fintype.card Ω:ℝ) * δ := by
  have he : ∑ i, cost (G i) ≤ (Fintype.card Ω:ℝ) * δ := by
    simpa using sum_le_sum (s := univ) (fun i _ => h i)
  refine le_trans ?_ he
  unfold cost
  rw [← mean_sum]
  apply mean_mono
  intro B
  rw [← mean_sum]
  apply mean_mono
  intro y
  exact (prob_mono (fun _ ⟨i,hi⟩ => ⟨i,mem_univ _,hi⟩)).trans
    (prob_union_le_sum univ (fun i => G i B y))

theorem prob_replace (P : (Fin n → Bool) → Ω → Prop) :
    prob (fun z => ∃ x, P x z) ≤ (2:ℝ)^n * mean (fun x => prob (P x)) := by
  have he : (Nat.card (Fin n → Bool):ℝ) = 2^n := by
    rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [mean,he,mul_div_cancel₀ _ (by positivity)]
  exact (prob_mono (fun _ ⟨i,hi⟩ => ⟨i,mem_univ _,hi⟩)).trans (prob_union_le_sum univ P)

theorem prob_pay (P : Ω → Prop) (E : Prop) (h : ∀ z, P z → E)
    (hp : E → prob P ≤ δ) : prob P ≤ δ * ind E := by
  by_cases hu : E
  · rw [ind_of_true hu,mul_one]
    exact hp hu
  rw [prob_of_empty (fun z hz => hu (h z hz)),ind_of_false hu,mul_zero]

end Bernoulli.Exchange
