module

public import Bernoulli.OpeningPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A negligible proportion of the conjectural main term at a fixed ordered triple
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

omit [DecidableEq I] in
theorem ready_relabel (e : Triple n ≃ I) (K : ℝ) :
    prob (fun A : Sample I => Ready K (relabel e A)) = prob (Ready (n := n) K) :=
  prob_equiv (relabel e) (fun _ => Iff.rfl)

theorem ready_price (hK : 64 ≤ K) :
    ∀ᶠ n in atTop, prob (Ready (n := n) K) / scale (n+3) ≤
      (coefficient K + 1) / digits n := by
  have hg : ∀ᶠ n in atTop, digits n ≤ n := by
    simpa only [one_mul,pow_one] using digits_poly 1 1
  filter_upwards [ready_cost,hg,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop K)] with n h hn hk
  have hd : 0 < (digits n:ℝ) := Nat.cast_pos.mpr (digits_pos n)
  rw [div_le_div_iff₀ (scale_pos (by omega)) hd]
  refine (mul_le_mul_of_nonneg_right (h K ⟨hK,hk⟩) hd.le).trans ?_
  rw [mul_assoc,scale,Nat.cast_add,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (price_budget hn K)
    (show (0:ℝ) ≤ (1/2:ℝ)^(n+3) by positivity)).trans_eq (by ring)

theorem ready_negligible (hK : 64 ≤ K) :
    Tendsto (fun n => prob (Ready (n := n) K) / scale (n+3)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop.comp digits_tendsto).const_div_atTop (coefficient K + 1))
    ?_ (ready_price hK)
  exact Eventually.of_forall fun n => div_nonneg (prob_nonneg _) (scale_pos (by omega)).le

end Bernoulli.Transfer
