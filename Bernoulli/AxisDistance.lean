module

public import Bernoulli.AxisRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed gap from every coordinate line for fresh solutions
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
variable {z : I → ℤ} {X : I → Bool} {d₀ : ℤ} {x₀ : Fin n → Bool}

theorem distance (hb : Arc.Bounded B) (hc : Clean δ B)
    (hx : Admissible Fresh B x₀) (i : Fin n) :
    δ < 160000 * mass (univ.erase i) (solveCol B x₀) := by
  let y := remainder (solveCol B x₀) i
  let T := errors (1/2) (mat B *ᵥ y)
  obtain ⟨f,hf⟩ := forced_pattern hx i
  have he : T ∉ thin (Fin n) δ := fun h => hc ⟨T,h,pattern_mark hx i f hf⟩
  rw [thin_mem,Fintype.card_fin,not_le] at he
  have hh := (error_cost (by norm_num : (0:ℝ) ≤ 1/2) _).trans (hb y)
  rw [Fintype.card_fin] at hh
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [← remainder_energy]
  change δ*n < 160000 * energy y * n
  exact he.trans_le (by unfold T; linarith only [hh])

omit [DecidableEq I] in
noncomputable def shrink (x : I → ℝ) := (√(1+energy x))⁻¹

omit [DecidableEq I] in
theorem shrink_pos (x : I → ℝ) : 0 < shrink x := by
  have := energy_nonneg x
  unfold shrink
  positivity

omit [DecidableEq I] in
theorem shrink_sq (x : I → ℝ) : shrink x ^ 2 = 1/(1+energy x) := by
  rw [shrink,inv_pow,sq_sqrt (by linarith only [energy_nonneg x]),one_div]

omit [DecidableEq I] in
theorem shrink_le (x : I → ℝ) : shrink x ≤ 1 := by
  have ht : shrink x ^ 2 ≤ 1 := by
    rw [shrink_sq]
    exact div_le_self (by norm_num) (le_add_of_nonneg_right (energy_nonneg x))
  nlinarith only [ht]

omit [DecidableEq I] in
theorem shrunk_energy (x : I → ℝ) : energy (shrink x • x) ≤ 1 := by
  have hp : 0 < 1 + energy x := by linarith only [energy_nonneg x]
  rw [energy_smul,shrink_sq,one_div,← div_eq_inv_mul,div_le_iff₀ hp]
  linarith

theorem one_removed (x : I → ℝ) (i : I) :
    (x i)^2 + mass (univ.erase i) x = energy x :=
  add_sum_erase _ (fun j => x j ^ 2) (mem_univ i)

theorem axis_ratio (hδ : 0 < δ) (hd : δ ≤ 1/4) (he : δ < 160000*mass (univ.erase i) x)
    (hi : |x i| ≤ 1) :
    δ/400000 ≤ mass (univ.erase i) (shrink x • x) := by
  have hp : 0 < 1 + energy x := by linarith only [energy_nonneg x]
  have hx : energy x ≤ 1 + mass (univ.erase i) x := by
    nlinarith only [one_removed x i,abs_le.mp hi]
  rw [mass_smul,shrink_sq,one_div,← div_eq_inv_mul,le_div_iff₀ hp]
  linarith only [he,
    mul_le_mul_of_nonneg_right hd (mass_nonneg (univ.erase i) x),mass_nonneg (univ.erase i) x,
    mul_le_mul_of_nonneg_left hx hδ.le]

end Bernoulli.Gap
