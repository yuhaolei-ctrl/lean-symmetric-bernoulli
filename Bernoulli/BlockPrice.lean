module

public import Bernoulli.BlockPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for each net direction with more independent row tests than coordinates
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
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}
variable {X Y C : ℝ} {P : Finset (Fin n)}

theorem Budget.win (hb : Budget α ε δ q h M) (hq : 0 < q)
    (hgap : (#R:ℝ) + α/2*n ≤ #S) :
    ((4096:ℝ)*M)^#R * (3*h/q)^#S ≤ exp (-(6*n:ℝ)) := by
  have hm := hb.precise.pos
  have hh := hb.pos
  have hl : 0 ≤ log (M:ℝ) := log_nonneg (by exact_mod_cast hm)
  have h1 : (#R:ℝ) ≤ n := by exact_mod_cast (card_le_univ R).trans_eq (Fintype.card_fin n)
  have h2 : (#S:ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin n)
  have he : log (3*h/q) + log M = log (3*h*M/q) := by
    rw [← log_mul (by positivity) (by positivity),div_mul_eq_mul_div]
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 (log_nonneg (by norm_num : (1:ℝ) ≤ 4096)),
    mul_le_mul_of_nonneg_right h2 (log_nonneg hb.offset),
    mul_le_mul_of_nonneg_right hb.price (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hgap hl,congrArg ((#S:ℝ) * ·) he]

def BlockTest (M : ℕ) (α h q : ℝ) (R S P : Finset (Fin n)) (B : Sample (Fin n)) :=
  (#R:ℝ) + α/2*n ≤ #S ∧ Disjoint S P ∧
    ∃ w ∈ supported R M, (∀ i ∈ P, |w i| ≤ h) ∧ q^2 ≤ mass P w ∧
      ∃ a ∈ grid n M, Matches S w (Band a h) B

theorem block_estimate (hb : Budget α ε δ q h M) (hq : 0 < q) (hm : M ≤ n)
    (R S P : Finset (Fin n)) :
    prob (BlockTest M α h q R S P) ≤ ((n:ℝ)+1)^4 * exp (-(6*n:ℝ)) := by
  by_cases he : (#R:ℝ) + α/2*n ≤ #S ∧ Disjoint S P
  · obtain ⟨hr,hd⟩ := he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.win hq hr) (by positivity))
    have hq' : 0 < h := hb.pos
    have hf : (#(supported R M):ℝ) ≤ ((4096:ℝ)*M)^#R := by exact_mod_cast supported_card R M
    rw [mul_left_comm]
    refine le_trans ?_ (mul_le_mul hf (mul_le_mul_of_nonneg_right (grid_size n M hm)
      (by positivity : 0 ≤ (3*h/q)^#S)) (by positivity) (by positivity))
    refine union_finsets (supported R M) (Q := fun w B =>
      (∀ i ∈ P, |w i| ≤ h) ∧ q^2 ≤ mass P w ∧
      ∃ a ∈ grid n M, Matches S w (Band a h) B) (fun _ h => h.2.2) ?_
    intro w _
    by_cases hx : (∀ i ∈ P, |w i| ≤ h) ∧ q^2 ≤ mass P w
    · refine union_finsets (grid n M) (Q := fun a => Matches S w (Band a h))
        (fun _ h => h.2.2) ?_
      intro a _
      exact single_rows hd hb.pos hq hx.1 hx.2 a
    rw [prob_of_empty (fun _ h => hx ⟨h.1,h.2.1⟩)]
    positivity
  rw [prob_of_empty (fun _ h => he ⟨h.1,h.2.1⟩)]
  positivity

end Bernoulli.Gap
