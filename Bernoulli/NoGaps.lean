module

public import Bernoulli.BlockWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No gaps in any linear combination of two inverse columns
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

omit [DecidableEq I] in
theorem gaps_of_unit (h : ∀ x : I → ℝ, energy x = 1 → Few A x → ∀ U : Finset I,
    α*Fintype.card I ≤ (#U:ℝ) → β ≤ mass U x) : NoGaps α β A := by
  intro x hx U hu
  by_cases h0 : x = 0
  · simp [h0,energy,mass]
  have he := energy_pos h0
  let a := (√(energy x))⁻¹
  have ha : a^2 = (energy x)⁻¹ := by rw [show a = (√(energy x))⁻¹ from rfl,inv_pow,sq_sqrt he.le]
  have hg : energy (a • x) = 1 := by rw [energy_smul,ha,inv_mul_cancel₀ he.ne']
  have hb := h _ hg (hx.smul a) U hu
  rwa [mass_smul,ha,← div_eq_inv_mul,le_div_iff₀ he] at hb

theorem gaps_typical (ha : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ Typical (fun _ B => NoGaps α β B) := by
  obtain ⟨ρ,ε,hr,_,he,hs⟩ := spread_typical
  let δ := min (α/4) (ρ/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hq : 0 < √(δ*ε/16) := by positivity
  obtain ⟨h,M,hb⟩ := accuracy ha he hd hq
  have ht := (bounded_typical.and hs)
  have hw := block_small hb hq
  have hM := hb.precise.pos
  refine ⟨1/(M:ℝ)^2,by positivity,?_⟩
  refine (Small.add ht hw).weaken ?_
  filter_upwards [eventually_ge_atTop 1,linear_eventual (half_pos hr) (4/h^2),
    linear_eventual (half_pos hd) 2] with n hn hn' hn''
  refine (prob_mono ?_).trans (prob_or_le _ _)
  intro B hf
  by_contra! hg
  have hA : Arc.Bounded B ∧ Spread ρ ε B := hg.1
  apply hf
  apply gaps_of_unit
  intro v hv hF R hR
  rw [Fintype.card_fin] at hR
  refine le_of_not_ge fun hm => hg.2 ?_
  exact signal hb hd he (min_le_left _ _) (min_le_right _ _) hn hn' hn'' hA.1 hA.2 hv hF hR hm

end Bernoulli.Gap
