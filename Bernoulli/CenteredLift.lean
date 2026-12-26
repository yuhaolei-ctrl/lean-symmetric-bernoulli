module

public import Bernoulli.ShortArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered representatives and real differences
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

open Cube ZMod

variable [NeZero q]

omit [DecidableEq I] in
theorem dual_bits (A : Sample I) (v : I → ℝ) :
    mat A *ᵥ v = (fun _ => ∑ i, v i) - (2:ℝ) • (bits A *ᵥ v) := by
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec,mulVec,dotProduct,dotProduct,mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  change sign (A s(i,j)) * v j = v j - 2*(bit (A s(i,j)) * v j)
  cases A s(i,j) <;> simp [sign]
  ring

omit [DecidableEq I] in
theorem sub_energy {A B : Sample I} (ha : Bounded A) (hb : Bounded B) (v : I → ℝ) :
    energy (bits A *ᵥ v - bits B *ᵥ v) ≤ 40000 * Fintype.card I * energy v := by
  have h := energy_sub_bound (mat B *ᵥ v) (mat A *ᵥ v)
  have he : mat B *ᵥ v - mat A *ᵥ v = (2:ℝ) • (bits A *ᵥ v - bits B *ᵥ v) := by
    rw [dual_bits,dual_bits,smul_sub,sub_sub_sub_cancel_left]
  rw [he,energy_smul] at h
  linarith only [h,ha v,hb v]

noncomputable def centered (x : ZMod q) : ℤ :=
  x.val - (q:ℤ) * round (lift x)

@[simp] theorem cast_centered (x : ZMod q) : (centered x:ZMod q) = x := by
  simp [centered]

theorem centered_real (x : ZMod q) :
    (centered x:ℝ) = (q:ℝ)*(lift x - round (lift x)) := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [centered,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,mul_sub,Cube.lift,
    mul_div_cancel₀ _ hq]

theorem centered_abs (x : ZMod q) : |centered x| ≤ (q:ℤ) := by
  have ht : |(centered x:ℝ)| ≤ q := by
    rw [centered_real,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((abs_sub_round _).trans (by norm_num))
  exact_mod_cast ht

omit [Fintype I] [DecidableEq I] in
theorem centered_vec (x : I → ZMod q) :
    realVec (centered ∘ x) = (q:ℝ) • (lift ∘ x - realVec (round ∘ lift ∘ x)) :=
  funext fun i => centered_real (x i)

end Bernoulli.Arc
