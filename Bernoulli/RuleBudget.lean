module

public import Bernoulli.RuleCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bound for the information in one inexpensive column
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I T J : Type} [Fintype I] {U L : Grid I} {b k K H m : ℕ} {P : ℝ}

noncomputable def ruleBudget (n k K : ℕ) (P : ℝ) : ℝ :=
  (20*P+1) / ((k:ℝ)+1) + 2*K * Real.log ((n:ℝ)+1)

noncomputable def columnBudget (n b m k K : ℕ) (P : ℝ) : ℝ :=
  Real.log ((b:ℝ)+1) + m * ruleBudget n k K P

theorem rule_budget (hb : 0 < b) (hb' : 1 ≤ Real.log b)
    (h : Cheapest L (b*b) U) (hp : charge b (minimum L b) ≤ P) (k K : ℕ) :
    ruleCost U (k+1) K ≤ ruleBudget (Fintype.card I) k K P := by
  let M := minimum L b
  have h0 := (minimum_spec L hb).1
  have h1 : charge (b*b) U ≤ charge (b*b) M := h.le_charge (Nat.mul_pos hb hb) h0
  rw [charge_square hb,charge_square hb] at h1
  have h2 : (finrank ℤ U:ℝ) * 2 + logSq U ≤ 2*P := by
    have hh := logSq_nonneg M
    change charge b M ≤ P at hp
    unfold charge at hp h1
    linarith only [hp,hh,h1,mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (finrank ℤ U))]
  have hl : totalLog (Residue U) - sizeLog (ballDigits U (k+1)) ≤ (20*P+1) / ((k:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
    have h3 : Real.log 8 + Real.log 2 ≤ 8 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [digit_coverage U k,h2,logSq_nonneg U,Nat.cast_nonneg (α := ℝ) (finrank ℤ U),
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (finrank ℤ U)),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add hl (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr (grid_le U)) le_rfl)) (by positivity))

theorem rule_budget_nonneg (k K n : ℕ) (hp : 0 ≤ P) : 0 ≤ ruleBudget n k K P := by
  refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg ?_))
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem column_budget_nonneg (b m k K n : ℕ) (hp : 0 ≤ P) : 0 ≤ columnBudget n b m k K P :=
  add_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (mul_nonneg (Nat.cast_nonneg _) (rule_budget_nonneg _ _ _ hp))

theorem column_budget [Finite J] [Nonempty J] (x : T → U)
    (hb : 0 < b) (hb' : 1 ≤ Real.log b) (h : Cheapest L (b*b) U)
    (hp : charge b (minimum L b) ≤ P) (hm : 2*b*H < 2^m)
    (hk : b * Fintype.card I * 4^(k+1) ≤ K^2)
    {z : J → T → ℤ} (hi : Function.Injective z) (hh : ∀ j t, |z j t| ≤ (H:ℤ))
    (hg : ∀ j, ∃ (d : ℕ) (f : U →ₗ[ℤ] ℤ), 0 < d ∧ d ≤ b ∧ ShortRule b f ∧
      ∀ t, f (x t) = (d:ℤ) * z j t) :
    totalLog J ≤ columnBudget (Fintype.card I) b m k K P := by
  have hk' := (Nat.mul_le_mul_right (4^(k+1)) (Nat.mul_le_mul_left b (grid_le U))).trans hk
  exact (short_outputs x hm hk' hi hh hg).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rule_budget hb hb' h hp k K) (Nat.cast_nonneg _)))

end Bernoulli.Parity
