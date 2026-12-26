module

public import Bernoulli.GridTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restriction and extension of a form in triangular coordinates
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Sum

variable {L : Parity.Grid (Unit ⊕ I)}

variable {E : Mat (Unit ⊕ I)} {a x : I → ℤ} {d : ℤ}

omit [DecidableEq I] in
theorem old_block (a : I → ℤ) :
    ((triangle R a t)ᵀ * E * triangle R a t).toBlocks₂₂ = Rᵀ * E.toBlocks₂₂ * R := by
  ext i j
  change ((triangle R a t)ᵀ * E * triangle R a t) (inr i) (inr j) = _
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,triangle,
    transpose_apply,fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,mul_zero,zero_add]
  rfl

omit [DecidableEq I] in
theorem mult_first (i : I) :
    (E * triangle R a t) (inr i) (inl ()) =
      (E.toBlocks₂₂ *ᵥ a + (t:ℤ) • (E.col (inl ()) ∘ inr)) i := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,Pi.add_apply,add_comm,
    Pi.smul_apply,smul_eq_mul,mul_comm (t:ℤ)]
  rfl

omit [DecidableEq I] in
theorem cross_block (he : augment A x d = (triangle R a t)ᵀ * E * triangle R a t) :
    x = Rᵀ *ᵥ (E.toBlocks₂₂ *ᵥ a + (t:ℤ) • (E.col (inl ()) ∘ inr)) := by
  funext i
  change augment A x d (inr i) (inl ()) = _
  rw [he,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique]
  simp only [mult_first]
  simp only [transpose_apply,triangle,fromBlocks_apply₁₂,Matrix.zero_apply,
    zero_mul,zero_add]
  rfl

omit [DecidableEq I] in
theorem head_block (hs : Eᵀ = E) (he : augment A x d = (triangle R a t)ᵀ * E * triangle R a t) :
    d = (a ⬝ᵥ E.toBlocks₂₂ *ᵥ a) + 2*(t:ℤ)*(a ⬝ᵥ (E.col (inl ()) ∘ inr)) +
      (t:ℤ)^2 * E (inl ()) (inl ()) := by
  let w := E.col (inl ()) ∘ inr
  have hm : (E * triangle R a t) (inl ()) (inl ()) =
      E (inl ()) (inl ()) * t + w ⬝ᵥ a := by
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique]
    apply congrArg (E (inl ()) (inl ()) * (t:ℤ) + ·)
    apply sum_congr rfl
    intro i _
    exact congrArg (· * a i) (congrArg (fun B : Mat (Unit ⊕ I) => B (inr i) (inl ())) hs)
  change augment A x d (inl ()) (inl ()) = _
  rw [he,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,hm]
  simp only [mult_first]
  change (t:ℤ) * _ + a ⬝ᵥ (E.toBlocks₂₂ *ᵥ a + (t:ℤ) • w) =
    _ + 2*(t:ℤ)*(a ⬝ᵥ w) + _
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm w a]
  ring

end Bernoulli.Frame
