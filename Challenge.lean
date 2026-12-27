module

public import Mathlib.Data.Sym.NatCard
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Singularity of a symmetric random sign matrix

A function from `Sym2 (Fin n)` to `Bool` assigns one bit to each unordered
pair with repetition. Uniform counting therefore gives independent fair
signs on and above the diagonal and copies them below it. Both limits
are over all natural dimensions. The determinant is over the reals.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

/-- For independent uniform signs on unordered pairs, including all diagonal
positions, the probability of a zero real determinant is asymptotic to
`n² (1/2)ⁿ`. The statement uses only Mathlib definitions. -/
theorem symmetric_bernoulli_singularity :
    Tendsto (fun n : ℕ =>
      ((Nat.card {ω : Sym2 (Fin n) → Bool //
        (Matrix.of (fun i j : Fin n => if ω s(i, j) then (-1 : ℝ) else 1)).det = 0} : ℝ) /
       (Nat.card (Sym2 (Fin n) → Bool) : ℝ)) /
      ((n : ℝ)^2 * (1/2 : ℝ)^n)) atTop (𝓝 1) := by
  sorry

/-- After excluding all equal and opposite row pairs, the remaining
singularity probability is little-o of `n² (1/2)ⁿ`. -/
theorem symmetric_bernoulli_residual :
    Tendsto (fun n : ℕ =>
      ((Nat.card {ω : Sym2 (Fin n) → Bool //
        let A := Matrix.of (fun i j : Fin n => if ω s(i, j) then (-1 : ℝ) else 1)
        A.det = 0 ∧ ¬ ∃ i j : Fin n, i ≠ j ∧ (A i = A j ∨ A i = -A j)} : ℝ) /
       (Nat.card (Sym2 (Fin n) → Bool) : ℝ)) /
      ((n : ℝ)^2 * (1/2 : ℝ)^n)) atTop (𝓝 0) := by
  sorry

end Bernoulli
