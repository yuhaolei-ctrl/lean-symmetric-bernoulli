module

public import Bernoulli.MassReindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous exceptional set for all admissible marks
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
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open ZoneBounds
variable {i j : ℕ}
set_option exponentiation.threshold 3000
variable [Fintype J] [DecidableEq J] {L : Set (I → ℝ)} {C : Mat I} {p P M : ℕ}
variable {Λ : Type} [Fintype Λ] {X : Ω → Mat I} {Y : Λ → Mat J}
variable {F G : ℝ} {R : Ω → Prop}

structure Cap (P : ℕ) (δ F : ℝ) (X : Ω → Mat I) (R : Ω → Prop) : Prop where
  finite : ∀ ω, R ω → Finite {L // Complete (X ω) L}
  weight : ∀ p : ℕ, p = 1 ∨ p.Prime → p ≤ P →
    mean (fun ω => ind (R ω) * mass p (X ω)) ≤ F/(p:ℝ)^2
  rare : prob (fun ω => ¬R ω) ≤ δ

omit [DecidableEq I] [DecidableEq J] in
theorem Cap.transfer (h : Cap P δ F X R) (e : I ≃ J) (f : Λ → Ω)
    (hf : ∀ g : Ω → ℝ, (∀ z, 0 ≤ g z) → mean (g ∘ f) ≤ G * mean g)
    (hg : 0 ≤ G) (he : ∀ z, (Y z).submatrix e e = X (f z)) :
    Cap P (G*δ) (G*F) Y (R ∘ f) := by
  have hh (z) (hr : R (f z)) : Finite {L // Complete ((Y z).submatrix e e) L} :=
    (he z).symm ▸ h.finite _ hr
  refine ⟨fun z hr => move_finite e (hh z hr),?_,?_⟩
  · intro p hp hle
    rw [mul_div_assoc]
    refine le_trans (mean_mono ?_) ((hf (fun ω => ind (R ω) * mass p (X ω))
      (fun _ => mul_nonneg (ind_nonneg _) (mass_nonneg _ _))).trans
        (mul_le_mul_of_nonneg_left (h.weight p hp hle) hg))
    intro z
    simp only [Function.comp_apply]
    by_cases hr : R (f z)
    · rw [← he]
      exact mul_le_mul_of_nonneg_left (move_mass e (hh z hr) p) (ind_nonneg _)
    rw [ind_of_false hr,zero_mul,zero_mul]
  rw [prob_eq_mean]
  refine (hf (fun ω => ind (¬R ω)) (fun _ => ind_nonneg _)).trans ?_
  rw [← prob_eq_mean]
  exact mul_le_mul_of_nonneg_left h.rare hg

theorem cap_shift (wz : Zone n l u) (c : Fin n → ℤ) (d : ℤ) :
    ∃ R, Cap (limit n u) (exp (-band n u 34)) (144 * exp 17) (framed c d) R := by
  obtain ⟨P,hP,hQ⟩ := wz.shifted_grid
  refine ⟨fun B => P B ∧ Good (limit n u) (cutoff n u) (framed c d B),
    fun _ h => h.2.finite,fun p hp hle => mass_estimate hp hle (fun a ha => hQ a ha c d),?_⟩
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
  linarith only [wz.absorb_const (i := 33) (by decide),he 23 (by decide),
    he 1 (by decide),he 31 (by decide),exp_pos (-band n u 33)]

end Bernoulli.Exchange
