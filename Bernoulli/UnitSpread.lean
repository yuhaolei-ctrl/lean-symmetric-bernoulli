module

public import Bernoulli.FewImages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform incompressibility when the image has at most two nonzero entries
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

theorem detect_few (hp : Precision δ (1/32) M) (hb : Arc.Bounded B)
    (hn : 2 ≤ δ/2*n) (hr : ¬Spread ρ (1/(M:ℝ)^2) B) :
    Detect ρ δ (1/32) M B := by
  unfold Spread at hr
  push Not at hr
  obtain ⟨v,hv,ha,R,hR,hq⟩ := hr
  obtain ⟨E,hE,hi⟩ := ha.constant
  obtain ⟨w,hw,he,he'⟩ := close_on hp hv.le hq.le
  obtain ⟨a₁,ha₁,ha₂⟩ := grid_exists hp.pos (sum_bound_fin hv.le)
  let S := E ∪ errors (1/32/2) (mat B *ᵥ (v-w))
  have hs : S ∈ thin (Fin n) δ :=
    omit_errors hb (by norm_num) he' ((show (#E:ℝ) ≤ 2 by exact_mod_cast hE).trans hn)
  refine ⟨R,hR,S,hs,w,hw,a₁,ha₁,a₁,ha₁,Or.inr ⟨unit_close hp hv he,rfl⟩,?_⟩
  intro i hii
  have hi' : i ∉ E ∧ i ∉ errors (1/32/2) (mat B *ᵥ (v-w)) :=
    not_or.mp (fun h => (mem_compl.mp hii) (mem_union_left _ (mem_union.mpr h)))
  exact Or.inl (nearby_band (ha₂.trans hp.half) (hi i hi'.1) hi'.2)

theorem spread_typical :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < ε ∧
      Typical (fun _ B => Spread ρ ε B) := by
  obtain ⟨δ,hd,hd',hc⟩ := choose_density (by norm_num : (0:ℝ) < 1/32)
    (by norm_num) (le_refl 1)
  obtain ⟨M,hp⟩ := precision_for hd (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨ρ,hρ,hρ',ht⟩ := detect_small hc hd' (by norm_num : (0:ℝ) < 1/32) hp.pos
  have hM := hp.pos
  refine ⟨ρ,1/(M:ℝ)^2,hρ,hρ',by positivity,?_⟩
  refine (Small.add bounded_typical ht).weaken ?_
  filter_upwards [linear_eventual (half_pos hd) 2] with n hn
  refine (prob_mono ?_).trans (prob_or_le _ _)
  intro B he
  exact or_iff_not_imp_left.mpr (fun hb => detect_few hp (not_not.mp hb) hn he)

end Bernoulli.Gap
