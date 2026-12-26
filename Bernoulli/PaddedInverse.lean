module

public import Bernoulli.ClusterPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Padding an inverse solution through one or two extensions
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}
variable {w : Unit ⊕ I → ℤ} {a : ℤ} {x y : I → ℤ}

def pin (A : Mat I) (v : I → ℤ) : (I → ℤ) →ₗ[ℤ] ℤ where
  toFun x := v ⬝ᵥ A.adjugate *ᵥ x
  map_add' x y := by rw [mulVec_add,dotProduct_add]
  map_smul' m x := by rw [mulVec_smul,dotProduct_smul]; rfl

theorem pin_pair (ha : A.det ≠ 0) (v y : I → ℤ) :
    ((pin A v y:ℤ):ℝ) = (A.det:ℝ)*pair A v y := by
  have h := pair_image ha v (A.adjugate *ᵥ y)
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,pair,realVec_smul,mulVec_smul,
    dotProduct_smul,smul_eq_mul] at h
  exact h.symm

theorem pin_zero (ha : A.det ≠ 0) (hy : pin A v y = 0) :
    realVec v ⬝ᵥ (over A)⁻¹ *ᵥ realVec y = 0 := by
  have he := pin_pair ha v y
  rw [hy,Int.cast_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Int.cast_ne_zero.mpr ha)

omit [DecidableEq I] in
theorem pad_equation {C : Mat I} {r s : I → ℝ}
    (h : over C *ᵥ r = s) (hu : realVec v ⬝ᵥ r = 0) (d : ℤ) :
    over (augment C v d) *ᵥ pad r = pad s := by
  rw [over_aug]
  funext i
  cases i with
  | inl i =>
    rw [augment_head,pad_head,mul_zero,zero_add]
    exact hu
  | inr i =>
    have he := augment_tail (B := over C) (y := realVec v) (a := (d:ℝ)) (pad r)
    rw [pad_head,zero_smul,zero_add] at he
    exact congrFun (he.trans h) i

omit [DecidableEq I] in
theorem rest_mul (T : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ) (x : I → ℝ) :
    unborder T *ᵥ x = rest (T *ᵥ pad x) := by
  funext i
  change _ = (T *ᵥ pad x) (inr i)
  unfold mulVec dotProduct
  conv_rhs => rw [Fintype.sum_sum_type,Fintype.sum_unique,pad_head,mul_zero,zero_add]
  rfl

omit [DecidableEq I] in
theorem rest_dot (w : Unit ⊕ I → ℝ) (r : I → ℝ) :
    w ⬝ᵥ pad r = rest w ⬝ᵥ r := by
  rw [split_dot,show topEntry (pad r) = 0 from rfl,mul_zero,zero_add]
  rfl

theorem inv_solved (ha : A.det ≠ 0) {r s : I → ℝ} (h : over A *ᵥ r = s) :
    (over A)⁻¹ *ᵥ s = r := by
  rw [← h,mulVec_mulVec,nonsing_inv_mul _ (over_unit ha),one_mulVec]

end Bernoulli.Reverse
