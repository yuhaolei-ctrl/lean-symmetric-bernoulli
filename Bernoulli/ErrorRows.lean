module

public import Bernoulli.SparseGridCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common exceptional row set for the image of a net approximation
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

noncomputable def errors (r : ℝ) (x : I → ℝ) :=
  univ.filter fun i => r < |x i|

omit [DecidableEq I] in
theorem small_after {i : I} (hi : i ∉ errors r x) : |x i| ≤ r := by
  simpa [errors] using hi

omit [DecidableEq I] in
theorem error_cost (hr : 0 ≤ r) (x : I → ℝ) :
    (#(errors r x):ℝ) * r^2 ≤ energy x := by
  refine le_trans ?_ (mass_le (errors r x) x)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro i hi
  exact (pow_le_pow_left₀ hr (mem_filter.mp hi).2.le 2).trans_eq (sq_abs _)

omit [DecidableEq I] in
theorem error_budget (hA : Arc.Bounded A) (hh : 0 < h)
    (hx : 40000 * energy (x-y) ≤ δ/2 * (h/2)^2) :
    (#(errors (h/2) (mat A *ᵥ (x-y))):ℝ) ≤ δ/2*Fintype.card I := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (h/2)^2 by positivity)
  refine ((error_cost (by positivity) _).trans (hA _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [DecidableEq I] in
theorem nearby_band (h1 : |a-b| ≤ h/2) (h2 : (mat A *ᵥ x) i = a)
    (hi : i ∉ errors (h/2) (mat A *ᵥ (x-y))) :
    Band b h ((mat A *ᵥ y) i) := by
  have he := small_after hi
  rw [mulVec_sub,Pi.sub_apply,h2] at he
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h1,abs_le.mp he])

theorem omit_errors {x y : Fin n → ℝ}
    (hb : Arc.Bounded B) (hh : 0 < h) (hx : 40000 * energy (x-y) ≤ δ/2 * (h/2)^2)
    (hR : (#R:ℝ) ≤ δ/2*n) :
    R ∪ errors (h/2) (mat B *ᵥ (x-y)) ∈ thin (Fin n) δ := by
  let W := errors (h/2) (mat B *ᵥ (x-y))
  have hl : (#(R ∪ W):ℝ) ≤ #R + (#W:ℝ) := by exact_mod_cast card_union_le R W
  have he : (#W:ℝ) ≤ δ/2*n := by simpa only [Fintype.card_fin] using error_budget hb hh hx
  rw [thin_mem,Fintype.card_fin]
  exact hl.trans (by linarith only [he,hR])

end Bernoulli.Gap
