module

public import Bernoulli.NoGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoding inverse quadratic tests by a constant off a small set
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

def Marked (R : Finset (Fin n)) (B : Sample (Fin n)) :=
  ∃ (z : Fin n → ℤ) (a t : ℤ), z ≠ 0 ∧ |a| ≤ 3 ∧ |t| ≤ 4 ∧
    (∀ i, |z i| ≤ 3) ∧ (∀ i ∉ R, z i = a) ∧ FixedQuad (realVec z) (t:ℝ) (bits B)

abbrev Label (R : Finset (Fin n)) := ↥(box 3) × ↥(box 4) × (R → ↥(box 3))

def markedVec (R : Finset (Fin n)) (s : Label R) (i : Fin n) :=
  if hi : i ∈ R then (s.2.2 ⟨i,hi⟩).val else s.1.val

def MarkTest (R : Finset (Fin n)) (s : Label R) (B : Sample (Fin n)) :=
  markedVec R s ≠ 0 ∧ FixedQuad (realVec (markedVec R s)) (s.2.1.val:ℝ) (bits B)

theorem encode (h : Marked R B) : ∃ s : Label R, MarkTest R s B := by
  obtain ⟨z,a,t,hz,ha,ht,hb,he,hq⟩ := h
  let s : Label R :=
    (⟨a,mem_box.mpr ha⟩,⟨t,mem_box.mpr ht⟩,fun i => ⟨z i,mem_box.mpr (hb i)⟩)
  have hv : markedVec R s = z := by
    ext i
    by_cases hi : i ∈ R
    · rw [markedVec,dite_eq_left hi]
    rw [markedVec,dite_eq_right hi,he i hi]
  refine ⟨s,?_⟩
  rw [MarkTest,hv]
  exact ⟨hz,hq⟩

theorem label_card (R : Finset (Fin n)) : Fintype.card (Label R) = 63*7^#R := by
  unfold Label
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun]
  simp only [Fintype.card_coe,card_box]
  ring

theorem marked_cost (h : Exchange.QuadRate n) (R : Finset (Fin n)) :
    prob (Marked R) ≤ 63*7^(#R) * (1/2:ℝ)^(n/4398046511104) := by
  have hf (s : Label R) : prob (MarkTest R s) ≤ (1/2:ℝ)^(n/4398046511104) := by
    by_cases hz : markedVec R s = 0
    · rw [prob_of_empty (fun _ h => h.1 hz)]
      positivity
    exact (prob_mono fun _ he => he.2).trans (h _ hz _)
  have he := Exchange.union_total (Marked R) (MarkTest R) (fun _ => encode) hf
  simpa only [label_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he

end Bernoulli.Gap
