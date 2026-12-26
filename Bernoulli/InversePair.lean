module

public import Bernoulli.RectangleCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse pairings of general integer matrices
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

open Module Submodule
variable {X : J → Bool → ℤ} {M : ℕ} {H : Matrix J J ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {p q w : I → ℤ} {Y : J → I → ℤ} {Z : J → ℤ}

noncomputable def pair (A : Mat I) (x y : I → ℤ) : ℝ :=
  realVec x ⬝ᵥ (over A)⁻¹ *ᵥ realVec y

theorem pair_symm (hs : Aᵀ = A) (x y : I → ℤ) : pair A x y = pair A y x := by
  rw [pair,pair,dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,
    ← over_transpose,hs,dotProduct_comm]

theorem pair_add (A : Mat I) (x y z : I → ℤ) :
    pair A (x+y) z = pair A x z + pair A y z := by
  rw [pair,realVec_add,add_dotProduct]
  rfl

theorem pair_mul (A : Mat I) (x y : I → ℤ) (a b : ℤ) :
    pair A (a • x) (b • y) = (a:ℝ)*b*pair A x y := by
  rw [pair,realVec_smul,realVec_smul,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

theorem pair_mixed (A : Mat I) (X : J → I → ℤ) (i j k l : J) :
    mixed (Matrix.of fun i j => pair A (X i) (X j)) i j k l =
      pair A (X i - X k) (X j - X l) := by
  simp only [mixed,of_apply,pair,realVec_sub,mulVec_sub,sub_dotProduct,dotProduct_sub]
  exact sub_sub_sub_comm _ _ _ _

theorem pair_image (ha : A.det ≠ 0) (x y : I → ℤ) :
    pair A x (A *ᵥ y) = ((x ⬝ᵥ y:ℤ):ℝ) := by
  rw [pair,← over_vec,mulVec_mulVec,nonsing_inv_mul _ (over_unit ha),one_mulVec]
  simp [realVec,dotProduct]

theorem pair_det (ha : A.det ≠ 0) (x y : I → ℤ) : Whole ((A.det:ℝ)*pair A x y) := by
  have h := pair_image ha x (A.adjugate *ᵥ y)
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,pair,realVec_smul,mulVec_smul,
    dotProduct_smul,smul_eq_mul] at h
  exact ⟨_,h.symm⟩

theorem pair_den (ha : A.det ≠ 0) (x y : I → ℤ) : Whole ((A.det.natAbs:ℝ)*pair A x y) :=
  den_nat.mpr (Int.natCast_dvd.mp (den_mul.mp (pair_det ha x y)))

theorem pair_reduce (hs : Aᵀ = A) (ha : A.det ≠ 0) (p q v w : I → ℤ) :
    Whole (pair A (A *ᵥ p + v) (A *ᵥ q + w) - pair A v w) := by
  rw [pair_add,pair_symm hs (A *ᵥ p),pair_image ha,pair_symm hs v,pair_add,
    pair_symm hs (A *ᵥ q),pair_image ha,pair_symm hs w v,← add_assoc,add_sub_cancel_right]
  exact (Whole.intCast _).add (Whole.intCast _)

theorem pair_factor (hs : Aᵀ = A) (ha : A.det ≠ 0)
    {x y : I → ℤ} (hp : A *ᵥ p + i • w = x) (hq : A *ᵥ q + j • w = y) :
    Whole (pair A x y - (i:ℝ)*j*pair A w w) := by
  rw [← hp,← hq,← pair_mul]
  exact pair_reduce hs ha _ _ _ _

end Bernoulli.Reverse
