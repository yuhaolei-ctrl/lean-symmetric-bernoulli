module

public import Bernoulli.GridAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading off marked counts and the large-index exception
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

open Real

variable {l u : ℕ} {B : Sample I}

variable {z : ℝ} {v : ℕ}

open Filter

variable {i b r D : ℕ}

noncomputable def marked (p M : ℕ) (A : Mat I) : ℝ :=
  ∑ m ∈ Icc 1 M with p ∣ m, count A m

theorem marked_pos (p M : ℕ) (A : Mat I) : 0 ≤ marked p M A :=
  sum_nonneg fun _ _ => count_pos

theorem marked_bound (p M : ℕ) (A : Mat I) :
    (p:ℝ)^2 * marked p M A ≤ moment p M 0 A := by
  rw [marked,Finset.mul_sum,sum_filter,moment]
  apply sum_le_sum
  intro m _
  rw [damp,pow_zero,div_one,boost,mark]
  split
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) count_pos
  exact mul_nonneg (by positivity) count_pos

def LargeIndex (K M : ℕ) (A : Mat I) := ∃ m ∈ Icc 1 M, K ≤ m ∧ ∃ G, Fits A m G

theorem large_bound {K : ℕ} (hl : LargeIndex K M A) (p : ℕ) :
    √(K:ℝ) ≤ moment p M 0 A := by
  obtain ⟨m,hm,hk,G,hg⟩ := hl
  have hc : 1 ≤ count A m := by
    have : Nonempty (Family A m) := ⟨G,hg⟩
    unfold count
    exact_mod_cast (show 1 ≤ Fintype.card (Family A m) from Fintype.card_pos)
  refine le_trans ?_ (single_le_sum (f := fun m => damp p 0 m * count A m)
    (fun _ _ => mul_nonneg (damp_pos _ _ _) count_pos) hm)
  rw [damp,pow_zero,div_one]
  exact (sqrt_le_sqrt (Nat.cast_le.mpr hk)).trans ((boost_root _ _).trans
    (le_mul_of_one_le_right (boost_pos _ _) hc))

variable {Ω : Type} [Fintype Ω] {P : Ω → Prop} {X : Ω → Mat I} {C : ℝ}

theorem marked_mean (hp : 0 < p)
    (h : mean (fun B => ind (P B) * moment p M 0 (X B)) ≤ C) :
    mean (fun B => ind (P B) * marked p M (X B)) ≤ C/(p:ℝ)^2 := by
  rw [le_div_iff₀' (by positivity),← mean_const_mul]
  refine le_trans (mean_mono ?_) h
  intro B
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (marked_bound _ _ _) (ind_nonneg _)

theorem large_tail {K : ℕ} (hk : 0 < K)
    (h : mean (fun B => ind (P B) * moment p M 0 (X B)) ≤ C) :
    prob (fun B => P B ∧ LargeIndex K M (X B)) ≤ C/√(K:ℝ) := by
  rw [prob_eq_mean,le_div_iff₀ (by positivity),← mean_mul_const]
  refine le_trans (mean_mono ?_) h
  intro B
  by_cases he : P B ∧ LargeIndex K M (X B)
  · rw [ind_of_true he,ind_of_true he.1,one_mul,one_mul]
    exact large_bound he.2 p
  rw [ind_of_false he,zero_mul]
  exact mul_nonneg (ind_nonneg _) (moment_pos _ _ _ _)

theorem grid_average_eventual (hd : 1 ≤ D) :
    ∀ᶠ n in atTop, let u := D*digits (digits n)
      ∃ P : Sample (Fin n) → Prop, prob (fun B => ¬P B) ≤ exp (-band n u 23) ∧
       (∀ p : ℕ, p.Prime → mean (fun B => ind (P B) *
         marked p (cutoff n u) (intBits B)) ≤ (8*exp 17)/(p:ℝ)^2) ∧
       ∀ K : ℕ, 0 < K → prob (fun B => P B ∧ LargeIndex K (cutoff n u) (intBits B)) ≤
         (8*exp 17)/√(K:ℝ) := by
  filter_upwards [zone_eventual hd] with n hw
  obtain ⟨P,hP,hQ⟩ := hw.grid_average
  exact ⟨P,hP,fun p hp => marked_mean hp.pos (hQ p hp),
    fun _ hk => large_tail hk (hQ 2 Nat.prime_two)⟩

end Bernoulli.Frame
