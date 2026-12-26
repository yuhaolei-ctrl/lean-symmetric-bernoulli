module

public import Bernoulli.TripleAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient deterministic covering statement for the exact leading term
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}
open Bernoulli.Frame Exchange
set_option exponentiation.threshold 3000
open Plane
variable {K : ℝ}
open scoped Topology
variable {c : ℝ}
variable {A : Sample (Pos n)} {i j k : Pos n} {P : Sample (Pos n) → Prop}

def Cover (n : ℕ) (K c : ℝ) : Prop :=
  ∃ E : Sample (Fin (n+2)) → Prop, prob E ≤ cutoff (n+2) ∧
    ∀ A : Sample (Pos n), Exceptional A → corank A = 1 → ¬Spoiled E A →
      c * ((n:ℝ)+3)^3 ≤ score K A

theorem simple_triples (hc : 0 < c) :
    ∀ᶠ n in atTop, Cover n K c → simpleProb (n+3) ≤
      ((n:ℝ)+3) * (1/2:ℝ)^(n+3) + prob (Ready (n := n) K) / c := by
  filter_upwards [spoiled_cost] with n hh H
  obtain ⟨E,he,h⟩ := H
  rw [simpleProb,prob_split _ (Spoiled E)]
  exact add_le_add ((prob_mono fun _ hp => hp.2).trans (hh E he))
    (triple_average hc fun A hp => h A hp.1.1 hp.1.2 hp.2)

theorem boundary_limit :
    Tendsto (fun n : ℕ => ((n:ℝ)+3) * (1/2:ℝ)^(n+3) / scale (n+3)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  simp only [Function.comp_apply,scale,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem main_of_cover (hK : 64 ≤ K) (hc : 0 < c) (h : ∀ᶠ n in atTop, Cover n K c) :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) := by
  rw [main_iff_simple,← tendsto_add_atTop_iff_nat 3]
  have ht := boundary_limit.add ((ready_negligible hK).div_const c)
  rw [zero_div,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (simple_nonneg (n+3))
      (scale_pos (by omega)).le
  filter_upwards [simple_triples hc,h] with n he hn
  rw [div_right_comm (prob _) _ c,← add_div]
  exact div_le_div_of_nonneg_right (he hn) (scale_pos (by omega)).le

end Bernoulli.Transfer
