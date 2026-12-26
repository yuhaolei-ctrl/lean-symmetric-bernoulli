module

public import Bernoulli.IntegerNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing a bilinear estimate through the norming set twice
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]

open Parity

variable {s : ℕ}

def Bounded (B : Sample I) := ∀ x,
  energy (mat B *ᵥ x) ≤ 40000 * Fintype.card I * energy x

omit [DecidableEq I] in
theorem bounded (B : Sample I)
    (h : ∀ x ∈ net I, ∀ y ∈ net I, realVec x ⬝ᵥ (mat B *ᵥ realVec y) ≤
      200 * Fintype.card I * √(Fintype.card I:ℝ)) : Bounded B := by
  let d := (Fintype.card I:ℝ)
  have hs : (mat B)ᵀ = mat B := by
    ext i j
    exact congrArg (fun z => sign (B z)) Sym2.eq_swap
  have hm (y : I → ℤ) (hy : y ∈ net I) :
      energy (mat B *ᵥ realVec y) ≤ (200*d)^2 := by
    by_cases hz : mat B *ᵥ realVec y = 0
    · simp [hz,energy,sq_nonneg]
    have hn : 0 < d := by
      have hi : Nonempty I := not_isEmpty_iff.mp (fun he => hz (funext fun i => isEmptyElim i))
      exact Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨x,hx,he⟩ := dual _ hz
    have hh : √(energy (mat B *ᵥ realVec y)) ≤ 200*d :=
      le_of_mul_le_mul_left ((he.trans (h x hx y hy)).trans_eq (mul_comm _ _)) (sqrt_pos.2 hn)
    exact (sq_sqrt (energy_nonneg _)).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hh _)
  intro x
  by_cases hz : mat B *ᵥ x = 0
  · have : energy (0:I → ℝ) = 0 := by simp [energy]
    rw [hz,this]
    exact mul_nonneg (by positivity) (energy_nonneg _)
  have hn : 0 < d := by
    have hi : Nonempty I := not_isEmpty_iff.mp (fun he => hz (funext fun i => isEmptyElim i))
    exact Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨y,hy,he⟩ := dual _ hz
  rw [dotProduct_mulVec,← mulVec_transpose,hs] at he
  have ht := (pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) he 2).trans
    ((dot_sq _ _).trans (mul_le_mul_of_nonneg_right (hm y hy) (energy_nonneg _)))
  rw [mul_pow,sq_sqrt hn.le,sq_sqrt (energy_nonneg _)] at ht
  apply le_of_mul_le_mul_left _ hn
  change d * energy (mat B *ᵥ x) ≤ d * (40000*d*energy x)
  exact ht.trans_eq (by ring)

end Bernoulli.Arc
