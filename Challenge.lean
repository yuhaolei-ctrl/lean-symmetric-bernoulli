module

public import Mathlib.Data.Sym.NatCard
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Symmetric Bernoulli matrices

A point of the finite sample space assigns one bit to each unordered pair with
repetition. In particular, the diagonal is random and there is exactly one
independent choice for the two positions of each off-diagonal pair.
-/

@[expose] public section

namespace Bernoulli

/-- Independent fair bits indexed by unordered pairs including the diagonal. -/
abbrev Sample (ι : Type) := Sym2 ι → Bool

/-- False means +1 and true means −1. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The real sign matrix of the sample. -/
def mat {ι : Type} (ω : Sample ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => sign (ω s(i, j))

/-- Uniform probability on a finite sample space. -/
noncomputable def prob {Ω : Type} [Finite Ω] (P : Ω → Prop) : ℝ :=
  (Nat.card {ω : Ω // P ω} : ℝ) / (Nat.card Ω : ℝ)

/-- Two distinct rows coincide up to one common sign. -/
def Repeated {ι : Type} (ω : Sample ι) : Prop :=
  ∃ i j : ι, i ≠ j ∧ (mat ω i = mat ω j ∨ mat ω i = -mat ω j)

/-- Singularity over the reals. -/
def Singular {ι : Type} [Fintype ι] [DecidableEq ι] (ω : Sample ι) : Prop :=
  (mat ω).det = 0

/-- The probability in the question. -/
noncomputable def p (n : ℕ) : ℝ :=
  prob (Singular (ι := Fin n))

/-- The contribution of equal or opposite rows. -/
noncomputable def d (n : ℕ) : ℝ :=
  prob (Repeated (ι := Fin n))

/-- The remaining contribution. -/
noncomputable def r (n : ℕ) : ℝ :=
  prob (fun ω : Sample (Fin n) => Singular ω ∧ ¬Repeated ω)

/-- The proposed leading term. -/
noncomputable def scale (n : ℕ) : ℝ := (n : ℝ)^2 * (1/2 : ℝ)^n

open Filter Topology Asymptotics

/-- Contribution of equal or opposite rows, both signs combined. -/
theorem repeated_asymptotic : Tendsto (fun n => d n / scale n) atTop (𝓝 1) := by
  sorry

/-- One-sided asymptotic lower bound for singularity. -/
theorem singular_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * scale n ≤ p n := by
  sorry

/-- Exact equivalence, with the remaining probabilistic bound on the right. -/
theorem main_iff_littleO :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔ r =o[atTop] scale := by
  sorry

end Bernoulli
