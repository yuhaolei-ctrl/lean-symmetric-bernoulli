module

public import Bernoulli.CountDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of the extension estimate to the binary distribution
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

def Eligible (A : Mat I) (M k : ℕ) :=
  0 < k ∧ M^2 ≤ 2^k ∧ ∃ J : Finset I, #J = 16*k ∧ ∀ (q : ℕ) [NeZero q], q ≤ M^2 →
    Orbit.Ready (A.map (Int.castRingHom (ZMod q))) J k

theorem modulus_le (hm : h*t ≤ M) : Chart.modulus h t ≤ M^2 := by
  unfold Chart.modulus
  by_cases hh : h = 0
  · simp [hh]
  have hl : t ≤ M := (Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero hh)).trans hm
  rw [sq,sq,mul_assoc,mul_comm t h]
  exact Nat.mul_le_mul hl hm

theorem price_test (C : Chart A h) [NeZero h] [NeZero t] (he : Eligible A M k)
    (hm : h*t ≤ M) (c : I → ℤ) (d : ℤ) :
    mean (fun x => mean (fun b => C.ways t (wordVec ℤ x + c) (pick 1 b + d))) ≤
      (1+error k)/((h:ℝ)*t^2) := by
  obtain ⟨J,hJ,hq⟩ := he.2.2
  have hu := modulus_le hm
  have hc := (hq _ hu).compare he.1 hJ (hu.trans he.2.1) (C.test t)
    (reduceVec _ c) d
  suffices mean (fun x => mean (fun b => C.ways t (wordVec ℤ x + c) (pick 1 b + d))) =
      (C.test t).binaryMean (reduceVec _ c) d by
    rw [this]
    refine hc.trans ((mul_le_mul_of_nonneg_left (C.mass t) (by linarith [error_pos k])).trans_eq ?_)
    ring
  unfold Test.binaryMean
  congr 1
  funext x
  congr 1
  funext b
  rw [← C.test_eval,add_comm (wordVec ℤ x),Chart.reduce_add,
    show wordVec ℤ x = intCol x from rfl,reduce_word,add_comm (pick (1:ℤ) b),Int.cast_add]
  cases b <;> simp [column]

set_option maxHeartbeats 450000 in
theorem price_layers [NeZero h] [NeZero t] (he : Eligible A M k) (hm : h*t ≤ M)
    (c : I → ℤ) (d : ℤ) :
    mean (fun x => mean (fun b => layers A h t (wordVec ℤ x + c) (pick 1 b + d))) ≤
      count A h * ((1+error k)/((h:ℝ)*t^2)) := by
  unfold layers
  simp_rw [mean_sum]
  rw [count,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro G _
  refine le_trans ?_ (price_test G.property.chart he hm c d)
  apply mean_mono
  intro x
  apply mean_mono
  intro b
  exact lifts_le G.property.chart

end Bernoulli.Frame
