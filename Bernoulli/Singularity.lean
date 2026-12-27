module

public import Bernoulli.TripleCount

/-!
# The asymptotic probability of singularity of a symmetric Bernoulli matrix
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Asymptotics

/-- The leading term, in the notation of the probability model. -/
theorem singular_asymptotic : Tendsto (fun n => p n / scale n) atTop (𝓝 1) :=
  Pole.main_of_families fun _ _ hK hτ _ => Pole.count_property hK hτ

/-- Singular matrices without an equal or opposite pair of rows contribute
a lower-order term. -/
theorem residual_littleO : r =o[atTop] scale :=
  main_iff_littleO.mp singular_asymptotic

/-- For independent uniform signs on unordered pairs, including all diagonal
positions, the probability of a zero real determinant is asymptotic to
`n² (1/2)ⁿ`. The statement uses only Mathlib definitions. -/
theorem symmetric_bernoulli_singularity :
    Tendsto (fun n : ℕ =>
      ((Nat.card {ω : Sym2 (Fin n) → Bool //
        (Matrix.of (fun i j : Fin n => if ω s(i, j) then (-1 : ℝ) else 1)).det = 0} : ℝ) /
       (Nat.card (Sym2 (Fin n) → Bool) : ℝ)) /
      ((n : ℝ)^2 * (1/2 : ℝ)^n)) atTop (𝓝 1) :=
  singular_asymptotic

/-- After excluding all equal and opposite row pairs, the remaining
singularity probability is little-o of `n² (1/2)ⁿ`. -/
theorem symmetric_bernoulli_residual :
    Tendsto (fun n : ℕ =>
      ((Nat.card {ω : Sym2 (Fin n) → Bool //
        let A := Matrix.of (fun i j : Fin n => if ω s(i, j) then (-1 : ℝ) else 1)
        A.det = 0 ∧ ¬ ∃ i j : Fin n, i ≠ j ∧ (A i = A j ∨ A i = -A j)} : ℝ) /
       (Nat.card (Sym2 (Fin n) → Bool) : ℝ)) /
      ((n : ℝ)^2 * (1/2 : ℝ)^n)) atTop (𝓝 0) :=
  main_iff_residual.mp singular_asymptotic

end Bernoulli
