module

public import Bernoulli.ShiftedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform good sets and marked maximal extensions of shifted matrices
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

noncomputable def flagCount (p : ℕ) (A : Mat I) : ℝ :=
  Nat.card {L // Complete A L ∧ Flag p L}

theorem mark_good {Ω : Type} [Fintype Ω] {X : Ω → Mat I} {P : Ω → Prop}
    {C : ℝ} {a : ℕ} (hp : p.Prime) (hle : p ≤ a)
    (h : mean (fun B => ind (P B) * moment p M 0 (X B)) ≤ C) :
    mean (fun B => ind (P B ∧ Good a M (X B)) * flagCount p (X B)) ≤ C/(p:ℝ)^2 := by
  refine le_trans (mean_mono ?_) (marked_mean hp.pos h)
  intro B
  by_cases hb : P B ∧ Good a M (X B)
  · rw [ind_of_true hb,ind_of_true hb.1,one_mul,one_mul]
    exact hb.2.flagged hp hle
  rw [ind_of_false hb,zero_mul]
  apply mul_nonneg (ind_nonneg _)
  exact sum_nonneg (fun i _ => count_pos)

namespace Zone
variable (wz : Zone n l u)
include wz

theorem good_of_control {A : Mat I} (hs : Aᵀ = A) (ha : A.det ≠ 0)
    (hc : Controlled (limit n u) A)
    (hm : ¬ LargeIndex (limit n u) (cutoff n u) A) :
    Good (limit n u) (cutoff n u) A :=
  ⟨hs,ha,hc,_,wz.limit_large,wz.limit_fit,
    (Nat.le_mul_of_pos_right _ (by have := wz.limit_large; omega)).trans wz.limit_fit,hm⟩

theorem shifted_good :
    ∃ P : Sample (Unit ⊕ Fin n) → Prop, ∀ (c : Fin n → ℤ) (d : ℤ),
      prob (fun B => ¬(P B ∧ Good (limit n u) (cutoff n u) (framed c d B))) ≤
        exp (-band n u 34) ∧
      ∀ p : ℕ, p.Prime → p ≤ limit n u →
        mean (fun B => ind (P B ∧ Good (limit n u) (cutoff n u) (framed c d B)) *
          flagCount p (framed c d B)) ≤ (144*exp 17)/(p:ℝ)^2 := by
  obtain ⟨P,hP,hQ⟩ := wz.shifted_grid
  refine ⟨P,fun c d => ⟨?_,fun p hp hle => mark_good hp hle (hQ p hp c d)⟩⟩
  have hk := wz.limit_large
  have h1 := wz.shifted_det c d
  have h2 := control_failure wz c d
  have h3 := (large_tail (by omega : 0 < limit n u) (hQ 2 Nat.prime_two c d)).trans
    wz.excessive
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add hP
    ((prob_or_le _ _).trans (add_le_add h1 ((prob_or_le _ _).trans
    (add_le_add h2 h3))))).trans ?_))
  · intro B hb
    by_contra! h
    rcases h with ⟨hP,ha,hc,hm⟩
    exact hb ⟨hP,wz.good_of_control (framed_symm _ _ _) ha (by tauto) (by tauto)⟩
  have he (i : ℕ) (hi : i ≤ 33) : exp (-band n u i) ≤ exp (-band n u 33) :=
    exp_le_exp.mpr (neg_le_neg (band_anti hi))
  have hd : 7 * exp (-band n u 33) ≤ exp (-band n u 34) := by
    have hl : (7:ℝ) ≤ exp (band n u 34) := by
      linarith only [add_one_le_exp (band n u 34),wz.big_band (i := 34) (by decide)]
    refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [wz.band_step 33,band_pos n u 34]
  linarith only [hd,he 23 (by decide),he 1 (by decide),he 31 (by decide)]

end Zone

end Bernoulli.Frame
