module

public import Bernoulli.AxisDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform energy away from small sets for all admissible solutions with a maximal pivot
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

theorem shrunk_apart (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : Arc.Bounded B) (hc : Clean δ B) (hx : Admissible Fresh B x₀)
    (hm : ∀ i, |solveCol B x₀ i| ≤ 1) :
    Apart (shrink (solveCol B x₀) • solveCol B x₀) (2*√(δ/10^10)) := by
  let v := shrink (solveCol B x₀) • solveCol B x₀
  have h (i : Fin n) : δ/400000 ≤ mass (univ.erase i) v :=
    axis_ratio hd hd' (distance hb hc hx i) (hm i)
  have he := sq_sqrt (show 0 ≤ δ/10^10 by positivity)
  constructor
  · refine le_trans ?_ ((h ⟨0,hn⟩).trans (mass_le _ _))
    linarith only [he,hd]
  intro i
  refine le_trans ?_ (h i)
  linarith only [he,hd]

theorem shrunk_twin (hx : Admissible Fresh B x₀) :
    Twin B (shrink (solveCol B x₀) • solveCol B x₀) := by
  let v := solveCol B x₀
  let w := shrink v • v
  let a := ∑ i, w i
  have ha : |a| ≤ (n:ℝ) := by simpa only [Fintype.card_fin] using sum_bound (shrunk_energy v)
  refine ⟨a,a-2*shrink v,∅,by linarith only [ha],?_,by simp,?_⟩
  · exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp ha,shrink_pos v,shrink_le v])
  intro i _
  change (mat B *ᵥ w) i = _ ∨ (mat B *ᵥ w) i = _
  have he : (mat B *ᵥ w) i = a - 2*(shrink v*bit (x₀ i)) := by
    rw [signed_image]
    have h1 : bits B *ᵥ w = shrink v • colVec x₀ := by
      rw [show w = shrink v • v from rfl,mulVec_smul,solveCol_eq hx.1]
    rw [h1]
    rfl
  cases h : x₀ i <;> simp [he,h,bit]

def Flat (ρ ε : ℝ) (B : Sample (Fin n)) :=
  ∀ X, Admissible Fresh B X → (∀ i, |solveCol B X i| ≤ 1) →
    Diffuse ρ ε (shrink (solveCol B X) • solveCol B X)

theorem flat_typical :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < ε ∧
      Typical (fun _ B => Flat ρ ε B) := by
  obtain ⟨δ,hd,hd',he⟩ := clean_typical
  obtain ⟨ρ,ε,hr,hr',hε,ht⟩ := robust_typical (by positivity : 0 < √(δ/10^10))
  refine ⟨ρ,ε,hr,hr',hε,((bounded_typical.and he).and ht).imp ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn B h
  intro X hx hm
  exact h.2 _ (shrunk_energy _) (shrunk_apart hn hd hd' h.1.1 h.1.2 hx hm)
    (shrunk_twin hx)

end Bernoulli.Gap
