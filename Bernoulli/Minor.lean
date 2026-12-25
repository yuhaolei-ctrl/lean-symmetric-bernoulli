module

public import Bernoulli.IntegralKernel
public import Bernoulli.ExponentialHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square divisors of principal minors

The principal cofactors of a corank-one sample are a common nonzero
integer times the squared coordinates of a primitive integer generator.
A pivot with non-negligible weight must therefore give a large square
divisor unless the sample already has a small kernel vector.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Sum

/-- The integer determinant is nonzero and has a square divisor large
enough to be forced by a short normalized but tall integral kernel vector. -/
def DeepSquare {n : ℕ} (B : Sample (Fin n)) : Prop :=
  (intBits B).det ≠ 0 ∧ ∃ d : ℤ, d^2 ∣ (intBits B).det ∧
    (exponentialHeight (n+1) : ℝ)^2 < 2 * ((n:ℝ)+1) * (d:ℝ)^2

variable {n : ℕ} {A : Sample (Fin (n+1))}

/-- Principal submatrix after removing position `i`. -/
def minorAt (i : Fin (n+1)) (A : Sample (Fin (n+1))) : Sample (Fin n) :=
  core (relabel (moveFirst i) A)

theorem minorAt_matrix (A : Sample (Fin (n+1))) (i : Fin (n+1)) :
    intBits (minorAt i A) = (intBits A).submatrix i.succAbove i.succAbove := by
  ext j k
  simp only [minorAt,intBits,Matrix.of_apply,Matrix.submatrix_apply,
    core_apply,relabel_apply,moveFirst_inr]

theorem cofactor_det (A : Sample (Fin (n+1))) (i : Fin (n+1)) :
    (intBits A).adjugate i i = (intBits (minorAt i A)).det := by
  rw [minorAt_matrix, adjugate_fin_succ_eq_det_submatrix, ← two_mul,
    pow_mul, neg_one_sq,one_pow,one_mul]

theorem int_det_ne {ι : Type} [Fintype ι] [DecidableEq ι] {B : Sample ι}
    (h : ¬BitSingular B) : (intBits B).det ≠ 0 := by
  intro e
  apply h
  rw [BitSingular, ← cast_det,e, Int.cast_zero]

theorem exists_nonzero_cofactor (hc : corank A = 1) :
    ∃ i, (intBits A).adjugate i i ≠ 0 := by
  have hs := corank_pos.mp (show 0 < corank A by omega)
  obtain ⟨v,hne,hv⟩ := exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  refine ⟨i,?_⟩
  rw [cofactor_det]
  apply int_det_ne
  let e := moveFirst i
  exact (core_invertible_iff ((corank_relabel e A).trans hc)
    (mem_null_relabel e hv) (comp_ne_zero e hne)).mpr hi

/-- Integral rank-one factorization, with the *same* coefficient in all
principal and mixed cofactors. -/
theorem integral_adjugate (hc : corank A = 1) :
    ∃ (u : Fin (n+1) → ℤ) (g : ℤ), Generator A u ∧ g ≠ 0 ∧
      ∀ i j, (intBits A).adjugate i j = g * u i * u j := by
  obtain ⟨i,hi⟩ := exists_nonzero_cofactor hc
  have hs := corank_pos.mp (show 0 < corank A by omega)
  obtain ⟨u,hg,_⟩ := generator_exists_at hc i (int_adj_mem hs i) hi
  obtain ⟨g,he⟩ := hg.adjugate hs
  refine ⟨u,g,hg,?_,he⟩
  intro h
  exact hi (by rw [he,h,zero_mul,zero_mul])

theorem minor_square {u : Fin (n+1) → ℤ} (hu : Generator A u) (hs : BitSingular A)
    (i : Fin (n+1)) : u i ^ 2 ∣ (intBits (minorAt i A)).det := by
  obtain ⟨g,hg⟩ := hu.adjugate hs
  exact ⟨g,by rw [← cofactor_det,hg]; ring⟩

theorem height_lt_energy {u : Fin (n+1) → ℤ} (hu : Generator A u)
    (hl : ¬LowKernel (exponentialHeight (n+1)) A) :
    (exponentialHeight (n+1) : ℝ)^2 < energy (realVec u) := by
  obtain ⟨i,hi⟩ : ∃ i, (exponentialHeight (n+1):ℤ) < |u i| := by
    by_contra! h
    exact hl ⟨u,hu.1,h,hu.2.1⟩
  have hi' : (exponentialHeight (n+1):ℝ) < |realVec u i| := by
    rw [realVec,← Int.cast_abs]
    exact_mod_cast hi
  have he := pow_lt_pow_left₀ hi' (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at he
  exact he.trans_le (single_le_sum (s := univ) (f := fun i => realVec u i ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i))

theorem short_forces_square (i : Fin (n+1)) (he : Exceptional A)
    (hl : ¬ LowKernel (exponentialHeight (n+1)) A) (hb : ¬ BitSingular (minorAt i A))
    (hshort : Short (minorAt i A) (cross (headRow (relabel (moveFirst i) A)))) :
    DeepSquare (minorAt i A) := by
  let e := moveFirst i
  have hc : corank A = 1 := by
    have h1 : corank (relabel e A) ≤ 1 := core_corank_le hb
    rw [corank_relabel] at h1
    exact le_antisymm h1 (corank_pos.mpr he.1)
  obtain ⟨u,_,hu,_,_⟩ := integral_adjugate hc
  refine ⟨int_det_ne hb,u i,minor_square hu he.1 i,?_⟩
  have hv := height_lt_energy hu hl
  have hp := energy_pivot hb (mem_null_relabel (moveFirst i) hu.2.1)
  rw [energy_comp,Function.comp_apply,moveFirst_inl] at hp
  rw [hp] at hv
  rw [Short,Fintype.card_fin] at hshort
  rw [mul_comm]
  exact hv.trans_le (mul_le_mul_of_nonneg_left hshort (sq_nonneg _))

end Bernoulli
