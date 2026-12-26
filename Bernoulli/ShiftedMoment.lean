module

public import Bernoulli.ShiftedBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One further moment comparison for a shifted border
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

theorem moment_zero (A : Mat I) (p M j : ℕ) : moment p M j A ≤ moment p M 0 A := by
  apply sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_right _ count_pos
  rw [damp,damp,pow_zero,div_one]
  exact div_le_self (boost_pos _ _) (one_le_pow₀ (by exact_mod_cast (mem_Icc.mp hm).1))

theorem shifted_step (A : Sample (Fin n)) (he : Eligible (intBits A) M k)
    (hp : p.Prime) (c : Fin n → ℤ) (d : ℤ) :
    mean (fun x => mean (fun b => moment p M 0 (framed c d (border A (pack b x))))) ≤
      18 * moment p M 0 (intBits A) := by
  simp only [framed_border]
  have hh := error_pos k
  refine (moment_step he hp 0 c d).trans (mul_le_mul ?_ (moment_zero _ _ _ _)
    (moment_pos _ _ _ _) (by norm_num))
  have hu : error k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [factor,pow_zero]
  linarith only [hu]

theorem shifted_trim (P : Sample (Fin n) → Prop) (hp : p.Prime) (M k : ℕ)
    (c : Fin n → ℤ) (d : ℤ) :
    mean (fun B => ind (P (core B) ∧ Eligible (intBits (core B)) M k) *
      moment p M 0 (framed c d B)) ≤
    18 * mean (fun A => ind (P A) * moment p M 0 (intBits A)) := by
  rw [mean_border,← mean_const_mul]
  simp only [core_border,mean_const_mul]
  rw [← mean_const_mul]
  apply mean_mono
  intro B
  by_cases he : P B ∧ Eligible (intBits B) M k
  · rw [ind_of_true he,ind_of_true he.1,one_mul,one_mul]
    exact shifted_step B he.2 hp c d
  rw [ind_of_false he,zero_mul]
  exact mul_nonneg (by norm_num) (mul_nonneg (ind_nonneg _) (moment_pos _ _ _ _))

namespace Zone
variable (wz : Zone n l u)
include wz

theorem eligible : prob (fun A : Sample (Fin n) =>
    ¬ Eligible (intBits A) (cutoff n u) (slots n u 20)) ≤ 3 * exp (-band n u 22) := by
  have he : n ≤ 8*n := by omega
  refine eligible_tail (wz.orbit_size he le_rfl) (wz.minor_window he le_rfl
    (by decide : 1 ≤ 20) (by decide)) (wz.safe _ he) (wz.fit_ceiling he) ?_
      (wz.fit_linear he le_rfl) wz.cut_power
  rw [allowance,band,floorCost,← pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem shifted_grid :
    ∃ P : Sample (Unit ⊕ Fin n) → Prop, prob (fun B => ¬ P B) ≤ 4 * exp (-band n u 23) ∧
      ∀ p : ℕ, p.Prime → ∀ (c : Fin n → ℤ) (d : ℤ),
        mean (fun B => ind (P B) * moment p (cutoff n u) 0 (framed c d B)) ≤ 144 * exp 17 := by
  obtain ⟨P,hP,hQ⟩ := wz.grid_average
  refine ⟨fun B => P (core B) ∧ Eligible (intBits (core B)) (cutoff n u) (slots n u 20),
    ?_,fun p hp c d => (shifted_trim P hp _ _ c d).trans
      ((mul_le_mul_of_nonneg_left (hQ p hp) (by norm_num)).trans_eq (by ring))⟩
  rw [prob_core (fun A => ¬(P A ∧ Eligible (intBits A) (cutoff n u) (slots n u 20)))]
  refine (prob_mono (fun _ h => not_and_or.mp h)).trans ((prob_or_le _ _).trans
    ((add_le_add hP wz.eligible).trans ?_))
  linarith only [exp_le_exp.mpr (neg_le_neg (band_anti (n := n) (u := u) (by decide : 22 ≤ 23)))]

end Zone

end Bernoulli.Frame
