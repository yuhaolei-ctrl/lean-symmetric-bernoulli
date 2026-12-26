module

public import Bernoulli.MatrixNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential tail for the norm of the centered matrix
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]

theorem single_tail [Nonempty I] {x y : I → ℤ} (hx : x ∈ net I) (hy : y ∈ net I) :
    prob (fun B : Sample I => 200 * Fintype.card I * √(Fintype.card I:ℝ) ≤
      realVec x ⬝ᵥ (mat B *ᵥ realVec y)) ≤ exp (-100 * Fintype.card I) := by
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hp := sqrt_pos.2 hd
  refine (form_test _ _ (1/√d) _ (by positivity)).trans (exp_le_exp.mpr ?_)
  have ht : energy (realVec x) * energy (realVec y) ≤ 10*d*(10*d) :=
    mul_le_mul ((in_net _).mp hx) ((in_net _).mp hy) (energy_nonneg _) (by positivity)
  have he : (1 / √d)^2 * (10*d*(10*d)) - 1/√d * (200*d*√d) = -100*d := by
    rw [div_pow,sq_sqrt hd.le]
    field_simp
    ring
  exact (sub_le_sub (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) le_rfl).trans_eq he

theorem norm_tail [Nonempty I] :
    prob (fun B : Sample I => ¬Bounded B) ≤ exp (-60 * Fintype.card I) := by
  classical
  let d := Fintype.card I
  let T := (net I) ×ˢ (net I)
  let P := fun p : (I → ℤ) × (I → ℤ) => fun B : Sample I =>
    200*d*√(d:ℝ) ≤ realVec p.1 ⬝ᵥ (mat B *ᵥ realVec p.2)
  refine le_trans ?_ ((prob_union_le_sum T P).trans ?_)
  · apply prob_mono
    intro B hB
    by_contra h
    apply hB
    exact bounded B fun x hx y hy => le_of_not_ge fun ht => h
      ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,ht⟩
  refine (sum_le_sum (s := T) (fun p hp =>
    single_tail (mem_product.mp hp).1 (mem_product.mp hp).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have he : (#T:ℝ) ≤ exp (24*d) := by
    refine le_trans (b := (4096:ℝ)^d * 4096^d) ?_ ?_
    · unfold T d
      rw [card_product]
      exact_mod_cast Nat.mul_le_mul net_card net_card
    · rw [← mul_pow,show (4096:ℝ)*4096 = 2^24 by norm_num,← pow_mul]
      have ht := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by
        linarith [add_one_le_exp (1:ℝ)]) (24*d)
      rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at ht
      exact ht
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold d
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end Bernoulli.Arc
