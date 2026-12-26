module

public import Bernoulli.CoverBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly shifted last rows and columns
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

def framed (c : I → ℤ) (d : ℤ) (B : Sample (Unit ⊕ I)) :=
  intBits B + augment (0 : Mat I) c d

omit [Fintype I] [DecidableEq I] in
theorem framed_border (c : I → ℤ) (d : ℤ) (B : Sample I) (x : I → Bool) (b : Bool) :
    framed c d (border B (pack b x)) =
      augment (intBits B) (intCol x+c) (pick 1 b+d) := by
  rw [framed,intBits_border]
  ext (i|i) (j|j)
  · rfl
  · rfl
  · rfl
  exact add_zero _

omit [Fintype I] [DecidableEq I] in
theorem framed_symm (c : I → ℤ) (d : ℤ) (B : Sample (Unit ⊕ I)) :
    (framed c d B)ᵀ = framed c d B := by
  rw [framed,transpose_add,intBits_symmetric,aug_symm transpose_zero]

theorem prob_core (P : Sample I → Prop) :
    prob (fun B => P (core B)) = prob P := by
  rw [prob_eq_mean,mean_border]
  simp only [core_border,mean_const,← prob_eq_mean]

theorem framed_det_le (c : Fin n → ℤ) (d : ℤ)
    {R : ℝ} (h : ∀ T : Mat (Fin (n+1)), Tᵀ = T →
      prob (fun A => (intBits A + T).det = 0) ≤ R) :
    prob (fun B => (framed c d B).det = 0) ≤ R := by
  let T := augment (0 : Mat (Fin n)) c d
  let e := (firstEquiv n).symm
  have hs : Tᵀ = T := aug_symm transpose_zero _ _
  refine le_trans ?_ (h (T.submatrix e e) (by rw [transpose_submatrix,hs]))
  apply le_of_eq
  refine prob_equiv (relabel e) ?_
  intro A
  change (framed c d A).det = 0 ↔ ((framed c d A).submatrix e e).det = 0
  rw [det_submatrix_equiv_self]

theorem control_failure (wz : Zone n l u) (c : Fin n → ℤ) (d : ℤ) :
    prob (fun B => (framed c d B).det ≠ 0 ∧ ¬Controlled (limit n u) (framed c d B)) ≤
      exp (-band n u 33) := by
  rw [prob_eq_mean,mean_border]
  refine le_trans ?_ (wz.rare_index (by omega) le_rfl c)
  apply mean_mono
  intro A
  rw [prob_eq_mean]
  apply mean_mono
  intro x
  rw [← mean_const (Ω := Bool) (ind (IndexFailure n u c A x))]
  apply mean_mono
  intro b
  rw [framed_border]
  by_cases h : IndexFailure n u c A x
  · rw [ind_of_true h]
    unfold ind
    split <;> norm_num
  simp only [IndexFailure,not_or,not_lt] at h
  rw [ind_of_false (fun he => he.2 (border_control h.1 h.2 he.1))]
  exact ind_nonneg _

end Bernoulli.Frame
