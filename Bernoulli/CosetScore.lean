module

public import Bernoulli.CosetDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded score for repeated restriction to a fiber

Carry along short representatives of distinct cosets of the current
lattice. Their number can increase by the full size of each quotient.
A small penalty for the radius keeps the score bounded above.
-/

@[expose] public section

namespace Bernoulli.Parity

variable {I T : Type} {R : ℕ} {v : T → I → ℤ}

structure Reps (L : Grid I) (v : T → I → ℤ) (R : ℕ) : Prop where
  small : ∀ t i, |v t i| ≤ (R:ℤ)
  separate : ∀ t u, v t - v u ∈ L → t = u

variable [Fintype I] [Finite T]

omit [Finite T] in
theorem box_count (h : ∀ t i, |v t i| ≤ (R:ℤ)) (hi : Function.Injective v) :
    Nat.card T ≤ (2*R+1)^Fintype.card I := by
  let f : T → I → Fin (2*R+1) := fun t i => ⟨(v t i + R).toNat, by
    have := abs_le.mp (h t i)
    omega⟩
  have hf : Function.Injective f := by
    intro a b he
    apply hi
    funext i
    have ht := congrArg Fin.val (congrFun he i)
    change (v a i + R).toNat = (v b i + R).toNat at ht
    have := abs_le.mp (h a i)
    have := abs_le.mp (h b i)
    omega
  simpa only [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := I)] using
    Nat.card_le_card_of_injective _ hf

theorem log_radius (n R t : ℕ) :
    (n:ℝ) * Real.log ((2*(t*R)+1:ℕ):ℝ) ≤
      n * Real.log ((2*(R:ℝ)+1) * (2*n+1)) + (t:ℝ)/2 := by
  have ht := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ((t:ℝ)+1)/(2*n+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at ht
  have h1 : ((n:ℝ) * (((t:ℝ)+1)/(2*n+1)-1)) ≤ t/2 := by
    field_simp
    nlinarith [sq_nonneg (n:ℝ)]
  have h2 : ((2*(t*R)+1:ℕ):ℝ) ≤ (2*(R:ℝ)+1)*(t+1) := by
    push_cast
    nlinarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity)] at h3 ⊢
  linarith only [h1,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)]

noncomputable def budget (n R : ℕ) : ℝ :=
  (n:ℝ) * Real.log ((2*(R:ℝ)+1) * (2*n+1))

theorem Reps.bound [Nonempty T] {L : Grid I} {t : ℕ} (h : Reps L v (t*R)) :
    totalLog T - (t:ℝ)/2 ≤ budget (Fintype.card I) R := by
  have hi : Function.Injective v := by
    intro a b he
    exact h.separate a b (by rw [he,sub_self]; exact L.zero_mem)
  have hp : 0 < Nat.card T := Nat.card_pos
  have hb := box_count h.small hi
  have hh := Real.log_le_log (show (0:ℝ) < Nat.card T by positivity) (Nat.cast_le.mpr hb)
  rw [Nat.cast_pow,Real.log_pow] at hh
  exact sub_le_iff_le_add.mpr (hh.trans (log_radius _ _ _))

end Bernoulli.Parity
