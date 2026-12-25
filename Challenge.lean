module

public import Mathlib.Data.Sym.NatCard
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Sqrt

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

/-- Read a bit as the real number 0 or 1. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- A real symmetric zero-one matrix, including its random diagonal. -/
def bits {ι : Type} (B : Sample ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => bit (B s(i,j))

/-- The matrix in the zero-one model has a zero row or two equal rows. -/
def TrivialRows {ι : Type} (B : Sample ι) : Prop :=
  (∃ i, ∀ j, B s(i,j) = false) ∨
  ∃ i j, i ≠ j ∧ ∀ k, B s(i,k) = B s(j,k)

/-- Singularity in the zero-one model. -/
def BitSingular {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) : Prop :=
  (bits B).det = 0

/-- The nontrivial singular event in the zero-one model. -/
def Exceptional {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) : Prop :=
  BitSingular B ∧ ¬TrivialRows B

/-- Real null space of the zero-one matrix. -/
noncomputable def nullSpace {ι : Type} [Fintype ι] (B : Sample ι) :
    Submodule ℝ (ι → ℝ) := LinearMap.ker (bits B).mulVecLin

/-- Real corank of the zero-one matrix. -/
noncomputable def corank {ι : Type} [Fintype ι] (B : Sample ι) : ℕ :=
  Module.finrank ℝ (nullSpace B)

/-- Probability of nontrivial singularity with corank exactly one. -/
noncomputable def simpleProb (n : ℕ) : ℝ :=
  prob (fun B : Sample (Fin n) => Exceptional B ∧ corank B = 1)

/-- Probability of a nontrivial singularity of corank at most `k`. -/
noncomputable def truncated (n k : ℕ) : ℝ :=
  prob (fun B : Sample (Fin n) => Exceptional B ∧ corank B ≤ k)

open Matrix

/-- The real zero-one vector given by a bit string. -/
def colVec {ι : Type} (x : ι → Bool) : ι → ℝ := fun i => bit (x i)

/-- Coordinates of the new column in the basis given by the old columns.
Used with the explicit condition that the core is invertible. -/
noncomputable def solveCol {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) (x : ι → Bool) : ι → ℝ := (bits B)⁻¹ *ᵥ colVec x

/-- The required diagonal entry for a singular extension of an invertible core. -/
noncomputable def quad {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) (x : ι → Bool) : ℝ := colVec x ⬝ᵥ solveCol B x

/-- An original column, in bit coordinates. -/
def oldCol {ι : Type} (B : Sample ι) (i j : ι) : Bool := B s(j,i)

/-- Column is nonzero and differs from all actual columns. -/
def Fresh {ι : Type} (B : Sample ι) (x : ι → Bool) : Prop :=
  x ≠ (fun _ => false) ∧ ∀ i, x ≠ oldCol B i

/-- A test applied to an exposed column. -/
abbrev Test (ι : Type) := Sample ι → (ι → Bool) → Prop

/-- Allowed new columns have a bit-valued form and an invertible core. -/
def Admissible {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Test ι) (B : Sample ι) (x : ι → Bool) : Prop :=
  ¬BitSingular B ∧ T B x ∧ ∃ a, bit a = quad B x

/-- Real-valued indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

/-- Uniform mean on a finite set. -/
noncomputable def mean {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Nat.card Ω : ℝ)

/-- Squared Euclidean norm, in the original coordinates. -/
def energy {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

/-- Reciprocal of the squared length of the kernel vector normalized
to have new coordinate 1. -/
noncomputable def colWeight {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) (x : ι → Bool) : ℝ :=
  1 / (1 + energy (solveCol B x))

/-- Sum over new, nonzero, admissible columns, weighted by the squared
mass of the new coordinate in the normalized kernel vector. -/
noncomputable def weightedCols {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) : ℝ :=
  ∑ x : ι → Bool, ind (Admissible Fresh B x) * colWeight B x

/-- Expected weighted count on a uniform core of order `n`. -/
noncomputable def weightedAvg (n : ℕ) : ℝ :=
  mean (weightedCols (ι := Fin n))

/-- A column whose normalized kernel vector has squared length at most
twice the ambient dimension. -/
def Short {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) (x : ι → Bool) : Prop :=
  1 + energy (solveCol B x) ≤ 2 * ((Fintype.card ι : ℝ)+1)

/-- Weighted count truncated at squared length twice the ambient dimension. -/
noncomputable def shortCols {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) : ℝ :=
  ∑ x : ι → Bool, ind (Admissible Fresh B x) * colWeight B x * ind (Short B x)

/-- Mean of the truncated weighted count. -/
noncomputable def shortAvg (n : ℕ) : ℝ := mean (shortCols (ι := Fin n))

/-- The coordinates on which the vector is nonzero. -/
noncomputable def supp {ι : Type} [Fintype ι] (v : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

/-- A zero-one matrix without trivial rows possessing a nonzero kernel
vector supported on at most m coordinates. -/
def Sparse {ι : Type} [Fintype ι] (m : ℕ) (A : Sample ι) : Prop :=
  ¬TrivialRows A ∧ ∃ v ∈ nullSpace A, v ≠ 0 ∧ (supp v).card ≤ m

/-- Number of columns satisfying a test. -/
noncomputable def countCols {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Test ι) (B : Sample ι) : ℕ := Nat.card {x // Admissible T B x}

/-- Mean number of columns satisfying a test. -/
noncomputable def avgCols {ι : Type} [Fintype ι] [DecidableEq ι] (T : Test ι) : ℝ :=
  mean fun B => (countCols T B : ℝ)

/-- Expected number of admissible nonzero columns distinct from the old ones. -/
noncomputable def freshAvg (n : ℕ) : ℝ := avgCols (Fresh (ι := Fin n))

/-- Base-two exponent of the allowed coordinate height. -/
def linearBits (n : ℕ) : ℕ := n / 68719476736

/-- Integer height allowed in the small-kernel bound. -/
def exponentialHeight (n : ℕ) : ℕ := 2 ^ linearBits n

/-- Integer vectors in the real coordinate space. -/
def realVec {ι : Type} (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)

/-- Existence of a nonzero integer kernel vector bounded coordinatewise by M. -/
def LowKernel {ι : Type} [Fintype ι] (M : ℕ) (B : Sample ι) : Prop :=
  ∃ v : ι → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (M : ℤ)) ∧ realVec v ∈ nullSpace B

def intBits {ι : Type} (A : Sample ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if A s(i,j) then 1 else 0

def DeepSquare {n : ℕ} (B : Sample (Fin n)) : Prop :=
  (intBits B).det ≠ 0 ∧ ∃ d : ℤ, d^2 ∣ (intBits B).det ∧
    (exponentialHeight (n+1) : ℝ)^2 < 2 * ((n:ℝ)+1) * (d:ℝ)^2

noncomputable def deepAvg (n : ℕ) : ℝ :=
  mean (fun B : Sample (Fin n) => ind (DeepSquare B) * shortCols B)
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

/-- Exact reduction to the ordinary symmetric zero-one model. -/
theorem singular_bit_prob (n : ℕ) :
    p (n+1) = prob (BitSingular (ι := Fin n)) := by
  sorry

/-- Under the same reduction the two exclusions agree as well. -/
theorem residual_bit_prob (n : ℕ) :
    r (n+1) = prob (Exceptional (ι := Fin n)) := by
  sorry

/-- A finite recursion obtained by adding a row and its matching column. -/
theorem corank_recursion (n k : ℕ) :
    truncated n (k+1) ≤ simpleProb n + (4/3 : ℝ) * truncated (n+1) k := by
  sorry

/-- Only corank one in the binary model need be controlled. -/
theorem main_iff_simple :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => simpleProb n / scale n) atTop (𝓝 0) := by
  sorry

/-- Exact mean formula for simple nontrivial singularities. -/
theorem simple_weighted_formula (n : ℕ) :
    simpleProb (n+1) = ((n:ℝ)+1) * (1/2 : ℝ)^(n+1) * weightedAvg n := by
  sorry

/-- The open target is equivalent to a sublinear first moment. -/
theorem main_iff_weighted :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => weightedAvg n / ((n:ℝ)+1)) atTop (𝓝 0) := by
  sorry

/-- The truncated weighted mean loses at most half the mass. -/
theorem weightedAvg_le_twice_short (n : ℕ) : weightedAvg n ≤ 2 * shortAvg n := by
  sorry

/-- The criterion can use a fixed cutoff on the squared norm. -/
theorem main_iff_short :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => shortAvg n / ((n:ℝ)+1)) atTop (𝓝 0) := by
  sorry

/-- A strict exponential improvement for sparse kernel vectors. -/
theorem sparse_exp (n : ℕ) :
    prob (Sparse (ι := Fin n) (n/128)) ≤ (9/20 : ℝ)^n := by
  sorry

/-- An alternative criterion on the unweighted count of admissible columns. -/
theorem main_iff_fresh :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => freshAvg n / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
  sorry

/-- Nontrivial kernel vectors of bounded integer height give an
exponentially negligible contribution. -/
theorem low_kernel_linear :
    ∀ᶠ n in atTop, prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧ LowKernel (exponentialHeight n) B)
      ≤ (9/20 : ℝ)^n + (1/4 : ℝ)^n := by
  sorry

/-- The weighted criterion can be restricted to large square divisors. -/
theorem main_iff_deep :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => deepAvg n / ((n:ℝ)+1)) atTop (𝓝 0) := by
  sorry

/-- Explicit exponential upper bound in the original sign model. -/
theorem singular_exponential :
    ∀ᶠ n : ℕ in atTop, p n ≤ (1/2:ℝ)^(n/2199023255552) := by
  sorry

end Bernoulli
