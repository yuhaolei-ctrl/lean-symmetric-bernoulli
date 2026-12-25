module

public import Bernoulli.UniformStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A convex recurrence for the tail of the corank
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Sum

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {q m k : ℕ} [Fact q.Prime]

noncomputable def rankTail (T : Matrix ι ι K) (r : ℕ) : ℝ :=
  prob fun A => r ≤ defect (binary K A + T)

@[simp] theorem rankTail_zero (T : Matrix ι ι K) : rankTail T 0 = 1 := by
  rw [rankTail,prob_eq_mean]
  simp only [Nat.zero_le,ind_of_true,mean_const]

omit [DecidableEq ι] in
theorem rankTail_relabel {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (T : Matrix ι ι K) (r : ℕ) : rankTail T r = rankTail (T.submatrix e e) r := by
  apply prob_equiv (relabel e)
  intro A
  rw [← defect_relabel e]
  rfl

omit [DecidableEq ι] in
theorem rankTail_split (T : Matrix ι ι K) (r : ℕ) :
    rankTail T r = rankTail T (r+2) + prob (fun A => r ≤ defect (binary K A + T) ∧
      ¬ r + 2 ≤ defect (binary K A + T)) := by
  rw [rankTail,prob_split _ (fun A => r+2 ≤ defect (binary K A + T))]
  congr 1
  apply prob_congr
  intro A
  exact and_iff_right_of_imp (fun h => Nat.le_trans (by omega : r ≤ r+2) h)

set_option maxHeartbeats 500000 in
theorem rankTail_step (h : MixRange q m k (Fintype.card ι))
    (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (ZMod q)) (hs : Tᵀ = T) (r : ℕ) :
    rankTail T (r+1) ≤ (1-1/(q:ℝ)) * rankTail (unborder T) (r+2) +
      1/(q:ℝ) * rankTail (unborder T) r + 5*(1/2:ℝ)^k := by
  let D := fun A => binary (ZMod q) A + unborder T
  let t := fun i => T (inl ()) (inr i)
  let a := fun b => pick 1 b + T (inl ()) (inl ())
  let R := fun (b : Bool) (p : Sample ι × (ι → Bool)) =>
    r + 1 ≤ defect (augment (D p.1) (wordVec (ZMod q) p.2 + t) (a b))
  have he : rankTail T (r+1) = mean (fun b => prob (R b)) := by
    rw [← prob_prod R]
    symm
    apply prob_equiv (exposeBorder ι).symm
    rintro ⟨b,A,x⟩
    change R b (A,x) ↔ r+1 ≤ defect (binary (ZMod q) (border A (pack b x)) + T)
    rw [binary_augment T hs]
  rw [he]
  refine le_trans (mean_mono (g := fun _ => (1-1/(q:ℝ)) * rankTail (unborder T) (r+2) +
    1/(q:ℝ) * rankTail (unborder T) r + 5*(1/2:ℝ)^k) ?_) (mean_const _).le
  intro b
  let P := fun A => r+2 ≤ defect (D A)
  let E := fun A => r ≤ defect (D A) ∧ ¬P A
  have h1 : prob (fun p : Sample ι × (ι → Bool) => P p.1) = rankTail (unborder T) (r+2) :=
    prob_fst P
  have h2 := step_on_any h (unborder T) (submatrix_symm hs inr) t (a b) E
  refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add h1.le h2) |>.trans_eq ?_)
  · apply prob_mono
    rintro ⟨A,x⟩ hx
    by_cases he : P A
    · exact Or.inl he
    right
    change r+1 ≤ defect (augment (D A) (wordVec (ZMod q) x + t) (a b)) at hx
    change ¬r+2 ≤ defect (D A) at he
    have hu := defect_augment_le (D A) (wordVec (ZMod q) x + t) (a b)
    have hlow : r ≤ defect (D A) := by omega
    have hpos := lt_of_lt_of_le (by omega : 0 < r+1) hx
    have hle : defect (D A) ≤ r+1 := by omega
    exact ⟨⟨hlow,he⟩,hpos,hle.trans hx⟩
  have hsplit : rankTail (unborder T) r = rankTail (unborder T) (r+2) + prob E :=
    rankTail_split _ _
  rw [hsplit]
  ring

end Bernoulli
