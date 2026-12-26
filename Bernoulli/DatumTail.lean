module

public import Bernoulli.BorderLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good determinant and quotient data on the retained minor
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

variable {x : I → Bool} {b : Bool}

variable {a r' L s g : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem framed_zero (B : Sample (Unit ⊕ I)) : framed 0 0 B = intBits B := by
  have he : augment (0 : Mat I) 0 0 = 0 := by
    ext (i|i) (j|j) <;> rfl
  rw [framed,he,add_zero]

namespace Zone
variable (wz : Zone n l u)
include wz

theorem singular_unit :
    prob (fun B : Sample (Unit ⊕ Fin n) => BitSingular B) ≤ exp (-band n u 1) := by
  refine le_trans (prob_mono ?_) (wz.shifted_det 0 0)
  intro B h
  rw [framed_zero,← Int.cast_eq_zero (α := ℝ),cast_det]
  exact h

theorem lost_column :
    prob (fun B : Sample (Unit ⊕ Fin n) =>
      IndexFailure n u 0 (core B) (cross (row (inl ()) B))) ≤ exp (-band n u 33) := by
  rw [prob_eq_mean,mean_border]
  refine le_trans ?_ (wz.rare_index (by omega) le_rfl 0)
  apply mean_mono
  intro A
  rw [prob_eq_mean]
  simp only [core_border,row_border]
  apply mean_mono
  intro x
  exact (mean_const (Ω := Bool) (ind (IndexFailure n u 0 A x))).le

theorem absorb_const (hi : i+1 ≤ 19000) :
    1000000 * exp (-band n u i) ≤ exp (-band n u (i+1)) := by
  have hl : (1000000:ℝ) ≤ exp (band n u (i+1)) := by
    linarith only [add_one_le_exp (band n u (i+1)),wz.big_band hi]
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [wz.band_step i,band_pos n u (i+1)]

theorem datum_tail :
    prob (fun B : Sample (Unit ⊕ Fin n) => ¬datum n u (intBits B)) ≤
      exp (-band n u 34) := by
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add wz.singular_unit
    ((prob_or_le _ _).trans (add_le_add wz.lost_column wz.few_new))).trans ?_))
  · intro B hb
    by_contra! he
    apply hb
    have h := datum_border wz (core B) (cross (row (inl ()) B)) (row (inl ()) B (inl ()))
    rw [pack_cross,border_core] at h
    exact h he.1 he.2.1 he.2.2
  have he (i : ℕ) (hi : i ≤ 33) : exp (-band n u i) ≤ exp (-band n u 33) :=
    exp_le_exp.mpr (neg_le_neg (band_anti hi))
  linarith only [wz.absorb_const (i := 33) (by decide),he 1 (by decide),he 31 (by decide),
    exp_pos (-band n u 33)]

end Zone

end Bernoulli.Frame
