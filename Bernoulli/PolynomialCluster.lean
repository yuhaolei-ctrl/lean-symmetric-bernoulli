module

public import Bernoulli.RankTwoTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection bins for all inverse images of norm at most the dimension
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

open Module Submodule
variable {P Q : Matrix I I ℝ} {L : Parity.Grid I} {B : Sample (Fin n)}

open Bulk
variable {x : J → Fin n → Bool} {r : ℕ} {T : ℝ}

section

variable {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix I D ℝ}

omit [DecidableEq I] in
theorem code_large (hQ : Qᵀ * Q = 1) {x : I → ℝ} (hx : energy x ≤ (n:ℝ)^2) (i : D) :
    |code Q n x i| ≤ ((2*n^2+1:ℕ):ℤ) := by
  exact code_box hQ (by linarith only [hx,sq_nonneg (n:ℝ)]) i

end

variable [Finite J] [Nonempty J]

theorem large_cluster (hn : 0 < n) (hB : ¬BitSingular B) (h : ¬ManySmall T r B) (ht : T ≤ (n:ℝ)^2)
    (hx : ∀ i, energy (solveCol B (x i)) ≤ (n:ℝ)^2) :
    ∃ S : Set J, S.Nonempty ∧
      totalLog J ≤ sizeLog S + r * Real.log (2*((2*n^2+1:ℕ):ℝ)+1) ∧
      ∀ i ∈ S, ∀ j ∈ S, T * energy (solveCol B (x i) - solveCol B (x j)) ≤ 22*n := by
  refine inverse_cluster hn hB h ht (fun i => Or.inr ?_)
  rw [Fintype.card_fin]
  exact hx i

end Bernoulli.Reverse
