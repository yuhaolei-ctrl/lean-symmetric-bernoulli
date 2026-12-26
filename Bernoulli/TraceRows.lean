module

public import Bernoulli.TwoIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent small-ball tests on disjoint rows of the symmetric matrix
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
variable {A : Sample I}

omit [DecidableEq I] in
theorem trace_row (A : Sample I) (x : I → ℝ) (i : I) :
    (mat A *ᵥ x) i = traceSum x (row i A) := by
  rw [mulVec,dotProduct_comm,dotProduct]
  rfl

theorem cross_trace (ht : Disjoint T U) (x : I → ℝ) (A : Sample I)
    (w : T → WordPair I) (i : T) :
    (mat (flipBlock T U ∅ w A) *ᵥ x) i =
      traceSum (keep Uᶜ x) (row i.val A) + traceSum (keep U x) (shiftRows T A w i).1 := by
  have he : Disjoint T (U ∪ ∅) := by simpa using ht
  rw [trace_row,traceSum,← sum_add_sum_compl U,keep_trace,keep_trace,add_comm]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j hj => ?_
    simp only [row,flipBlock_eq he,ite_eq_right (mem_compl.mp hj),notMem_empty,ite_false]
  refine sum_congr rfl fun j hj => ?_
  simp only [row,flipBlock_eq he,ite_eq_left hj]

def Matches (T : Finset I) (x : I → ℝ) (Q : ℝ → Prop) (A : Sample I) :=
  ∀ i ∈ T, Q ((mat A *ᵥ x) i)

theorem independent_rows (ht : Disjoint T U) {Q : ℝ → Prop}
    (he : ∀ b : ℝ, prob (fun s => Q (b + traceSum (keep U x) s)) ≤ p) :
    prob (Matches T x Q) ≤ p^#T := by
  apply prob_randomize_le _ (flipBlock T U ∅)
  intro A
  let b := fun i : T => traceSum (keep Uᶜ x) (row i.val A)
  let P := fun (i : T) (w : WordPair I) => Q (b i + traceSum (keep U x) w.1)
  calc
    _ ≤ prob (fun w => ∀ i, P i (shiftRows T A w i)) := by
      refine prob_mono ?_
      intro w hw i
      have hf := hw i.val i.property
      rw [cross_trace ht] at hf
      exact hf
    _ = prob (fun w : T → WordPair I => ∀ i, P i (w i)) :=
      prob_equiv (shiftRows T A) (fun _ => Iff.rfl)
    _ ≤ _ := by
      rw [prob_pi P]
      have hh (i : T) (_ : i ∈ univ) : prob (P i) ≤ p := by
        unfold P
        rw [prob_fst (fun s => Q (b i + traceSum (keep U x) s))]
        exact he _
      simpa only [prod_const,card_univ,Fintype.card_coe] using
        prod_le_prod₀ (s := (univ : Finset T)) (fun i _ => prob_nonneg (P i)) hh

end Bernoulli.Gap
