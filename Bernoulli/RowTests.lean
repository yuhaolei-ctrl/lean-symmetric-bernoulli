module

public import Bernoulli.TraceRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-interval and two-interval estimates on a set of rows
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
variable {A : Sample I}

def Band (t h z : ℝ) := |z-t| ≤ h
def Bands (a b h z : ℝ) := Band a h z ∨ Band b h z

theorem single_rows (ht : Disjoint T U) (hh : 0 < h) (hq : 0 < q)
    (hx : ∀ i ∈ U, |x i| ≤ h) (hy : q^2 ≤ mass U x) (t : ℝ) :
    prob (Matches T x (Band t h)) ≤ (3*h/q)^#T := by
  refine independent_rows ht ?_
  intro b
  have hs : ∀ i, |keep U x i| ≤ h := by
    intro i
    by_cases hi : i ∈ U
    · simpa [keep,hi] using hx i hi
    simp [keep,hi,hh.le]
  have he : q^2 ≤ energy (keep U x) := by rw [keep_energy]; exact hy
  have hp := interval_bound hh.le hs ((by positivity : 0 < q^2).trans_le he) (t-b)
  have hu := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le he)
    (prob_nonneg (Near (keep U x) (t-b) h))
  rw [le_div_iff₀ hq,mul_comm]
  refine le_trans ?_ (hu.trans hp)
  refine le_of_eq (congrArg (q * ·) (prob_congr ?_))
  intro s
  rw [Band,Near,show b + traceSum (keep U x) s - t = traceSum (keep U x) s - (t-b) by ring]

theorem double_rows (ht : Disjoint T U) (hh : 0 < h)
    (hx : keep U x = x) (hy : Apart x h) (a b : ℝ) :
    prob (Matches T x (Bands a b h)) ≤ (3/4:ℝ)^#T := by
  refine independent_rows ht ?_
  intro c
  rw [hx]
  refine le_trans ?_ (two_intervals hh hy (a-c) (b-c))
  refine le_of_eq (prob_congr ?_)
  intro s
  rw [Bands,Band,Band,TwoNear,Near,Near,show c+traceSum x s-a = traceSum x s-(a-c) by ring,
    show c+traceSum x s-b = traceSum x s-(b-c) by ring]

end Bernoulli.Gap
