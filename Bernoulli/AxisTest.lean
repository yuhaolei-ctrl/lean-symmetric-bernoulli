module

public import Bernoulli.AxisLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform exclusion of low-complexity targets for an inverse quadratic form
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

def Clean (δ : ℝ) (B : Sample (Fin n)) :=
  ¬∃ R ∈ thin (Fin n) δ, Marked R B

theorem target_rate (hn : 10^15 ≤ n) :
    (1/2:ℝ)^(n/4398046511104) ≤ exp (-(2*(1/10^16)*n)) := by
  have he : (n:ℝ) ≤ 10^15 * ((n/4398046511104:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 10^15 * (n/4398046511104) by omega)
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  linarith only [he,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (n/4398046511104)),
    Nat.cast_nonneg (α := ℝ) (n/4398046511104)]

theorem clean_typical :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ Typical (fun _ B => Clean δ B) := by
  obtain ⟨δ,hd,hd',h⟩ := choose_density (by norm_num : (0:ℝ) < 1/10^16)
    (by norm_num) (by norm_num : (1:ℝ) ≤ 7)
  refine ⟨δ,hd,hd',?_⟩
  simp only [Typical,Clean,not_not]
  refine thin_union (P := fun _ => Marked) (by norm_num : (0:ℝ) < 1/10^16)
    (by decide : 1 ≤ 1000000) h ?_
  filter_upwards [fixed_quad_exp,eventually_ge_atTop (10^15)] with n he hn R _
  have h1 : (63:ℝ) ≤ n := by exact_mod_cast (show 63 ≤ n by omega)
  refine (marked_cost he R).trans ?_
  rw [pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity))
    (target_rate hn) (by positivity) (by positivity)

end Bernoulli.Gap
