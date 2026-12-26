module

public import Bernoulli.ThinUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized row tests for vectors concentrated on few coordinates
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}

def SparseTest (M : ℕ) (h : ℝ) (R S : Finset (Fin n)) (B : Sample (Fin n)) :=
  ∃ y ∈ supported R M, Apart y h ∧ ∃ a ∈ grid n M, ∃ b ∈ grid n M,
    Matches (S ∪ R)ᶜ y (Bands a b h) B

theorem test_estimate (hh : 0 < h) (M : ℕ) (R S : Finset (Fin n)) :
    prob (SparseTest M h R S) ≤
      (#(supported R M):ℝ) * (#(grid n M) * (#(grid n M) * (3/4:ℝ)^#((S ∪ R)ᶜ))) := by
  refine union_finsets (supported R M) (Q := fun y B =>
    Apart y h ∧ ∃ a ∈ grid n M, ∃ b ∈ grid n M,
    Matches (S ∪ R)ᶜ y (Bands a b h) B) (fun _ h => h) ?_
  intro y hy
  by_cases he : Apart y h
  · simp only [he,true_and]
    refine union_finsets (grid n M) (Q := fun a B =>
      ∃ b ∈ grid n M, Matches (S ∪ R)ᶜ y (Bands a b h) B) (fun _ h => h) ?_
    intro a _
    refine union_finsets (grid n M) (Q := fun b => Matches (S ∪ R)ᶜ y (Bands a b h))
      (fun _ h => h) ?_
    intro b _
    exact double_rows (Disjoint.mono_right subset_union_right disjoint_compl_left)
      hh (fixed_support hy) he a b
  simp only [he,false_and,prob_false]
  positivity

theorem thin_card {R : Finset (Fin n)} (hR : R ∈ thin (Fin n) δ) :
    (#R:ℝ) ≤ δ*n := by simpa only [Fintype.card_fin] using (thin_mem _).mp hR

theorem test_gain (hρ : ρ ≤ 1/4) (hδ : δ ≤ 1/4) (hR : R ∈ thin (Fin n) ρ)
    (hS : S ∈ thin (Fin n) δ) :
    (3/4:ℝ)^#((S ∪ R)ᶜ) ≤ exp (-((n:ℝ)/8)) := by
  have h1 := (thin_card hR).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
  have h2 := (thin_card hS).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
  have hc : (#((S ∪ R)ᶜ):ℝ) + #(S ∪ R) = n := by
    exact_mod_cast (card_compl_add_card (S ∪ R)).trans (Fintype.card_fin _)
  have hu : (#(S ∪ R):ℝ) ≤ #S + (#R:ℝ) := by exact_mod_cast card_union_le S R
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  linarith only [h1,h2,hc,hu,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4))
    (Nat.cast_nonneg (α := ℝ) #((S ∪ R)ᶜ))]

end Bernoulli.Gap
