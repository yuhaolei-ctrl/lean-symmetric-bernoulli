module

public import Bernoulli.AxisShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every almost constant or almost old admissible column triggers a marked event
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

def value (b : Bool) : ℤ := if b then 1 else 0

def slope (f : Bool → Bool) : ℤ := value (f true) - value (f false)

theorem slope_bound (f : Bool → Bool) : |slope f| ≤ 1 := by
  cases h : f true <;> cases e : f false <;> norm_num [slope,value,h,e]

theorem target_int (hd : |d₀| ≤ 1) (a b c : Bool) :
    ∃ t : ℤ, |t| ≤ 4 ∧ bit a - 2*(d₀:ℝ)*bit b + (d₀:ℝ)^2*bit c = t := by
  refine ⟨value a - 2*d₀*value b + d₀^2*value c,?_,?_⟩
  · rw [abs_le] at hd
    have he : d₀ = -1 ∨ d₀ = 0 ∨ d₀ = 1 := by omega
    rcases he with rfl|rfl|rfl <;> cases a <;> cases b <;> cases c <;> norm_num [value]
  have hv (b : Bool) : (value b:ℝ) = bit b := by cases b <;> norm_num [bit,value]
  push_cast
  rw [hv,hv,hv]

theorem test_shift (hd : |d₀| ≤ 1) (hx : Admissible Fresh A X) (i : I) :
    ∃ t : ℤ, |t| ≤ 4 ∧ FixedQuad (realVec (shift A X i d₀)) (t:ℝ) (bits A) := by
  obtain ⟨a,ha⟩ := hx.2.2
  obtain ⟨t,ht,he⟩ := target_int hd a (X i) (A s(i,i))
  refine ⟨t,ht,hx.1,?_⟩
  change dualPair A _ _ = _
  rw [shift_quad hx.1,← ha,he]

theorem pattern_mark (hx : Admissible Fresh B x₀) (i : Fin n) (f : Bool → Bool)
    (hf : ∀ j ∉ R, x₀ j = f (oldCol B i j)) : Marked R B := by
  obtain ⟨t,ht,he⟩ := test_shift (slope_bound f) hx i
  refine ⟨shift B x₀ i (slope f),value (f false),t,shift_ne hx.2.1 i,?_,ht,
    shift_bound (slope_bound f) B x₀ i,?_,he⟩
  · cases h : f false <;> norm_num [value,h]
  intro j hj
  rw [shift_formula]
  change value (x₀ j) - slope f * value (oldCol B i j) = _
  rw [hf j hj]
  cases oldCol B i j <;> simp [slope,value]

end Bernoulli.Gap
