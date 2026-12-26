module

public import Bernoulli.WordGain

/-!
# A simultaneous tail bound for short inverse images

Only a small exceptional set of matrices can have many short candidates
while their integer column span can be enlarged by one vector to a
lattice of relatively small index.
-/

@[expose] public section

namespace Bernoulli

open Filter Matrix Finset Parity

variable {n l u : ℕ}

def BranchExcess (l u : ℕ) (B : Sample (Fin n)) : Prop :=
  ¬BitSingular B ∧ ∃ v, 2 * (n:ℝ) ≤ Real.log (branchCount B:ℝ) * 2^u ∧
    1600000000000000000 * logIndex B v ≤ (l:ℝ) * Real.log (branchCount B:ℝ)

theorem branch_bound (w : Window n l u) :
    prob (BranchExcess (n := n) l u) ≤ (1+((n:ℝ)+1)^2) * (1/2:ℝ)^(n*u) := by
  refine le_trans (prob_mono ?_) (branch_failure_bound w)
  rintro B ⟨hB,v,hr,he⟩
  by_contra hg
  have : Nonempty (Subtype (Branch B)) := by
    let x : Fin n → Bool := fun _ => false
    have hx : colVec x = 0 := by ext i; simp [colVec,x,bit]
    have hq : solveCol B x = 0 := by rw [solveCol,hx,mulVec_zero]
    refine ⟨⟨x,hB,?_,?_⟩⟩
    · left
      rw [Short,hq]
      simp only [energy,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
        sum_const_zero,add_zero]
      linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n))]
    · rw [quad,hx,zero_dotProduct]
      exact Whole.zero
  exact (branch_gain w hg v (Subtype.val (p := Branch B)) Subtype.val_injective
    Subtype.property hr).not_ge he

theorem branch_bound_eventually {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let l := digits n
    let u := D * digits l
    prob (BranchExcess (n := n) l u) ≤ (1+((n:ℝ)+1)^2) * (1/2:ℝ)^(n*u) := by
  filter_upwards [window_eventual hD] with n hw
  exact branch_bound hw

end Bernoulli
