module

public import Bernoulli.IntegralRectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block equations for a real solution of an integral bordered system
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

abbrev topEntry (x : Unit ⊕ I → K) : K := x (inl ())
abbrev rest (x : Unit ⊕ I → K) : I → K := x ∘ inr
def attach (a : K) (x : I → K) : Unit ⊕ I → K := Sum.elim (fun _ => a) x

omit [Fintype I] [DecidableEq I] in
theorem attach_eta (x : Unit ⊕ I → K) : attach (topEntry x) (rest x) = x := by
  funext i
  cases i <;> rfl

omit [DecidableEq I] in
theorem split_dot [CommRing K] (x y : Unit ⊕ I → K) :
    x ⬝ᵥ y = topEntry x * topEntry y + rest x ⬝ᵥ rest y := by
  unfold dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem over_aug (A : Mat I) (v : I → ℤ) (d : ℤ) :
    over (augment A v d) = augment (over A) (realVec v) d := by
  ext (i|i) (j|j) <;> rfl

noncomputable def diff (A : Mat I) (v : I → ℤ) (Y : Unit ⊕ I → ℤ) :=
  ((topEntry Y:ℤ):ℝ) - pair A v (rest Y)

noncomputable def pivot (A : Mat I) (v : I → ℤ) (d : ℤ) := (d:ℝ) - pair A v v

theorem diff_integer (ha : A.det ≠ 0) (v : I → ℤ) (Y : Unit ⊕ I → ℤ) :
    Whole ((A.det:ℝ)*diff A v Y) := by
  rw [diff,mul_sub]
  exact ((Whole.intCast _).mul (Whole.intCast _)).sub (pair_det ha _ _)

theorem det_pivot (ha : A.det ≠ 0) (v : I → ℤ) (d : ℤ) :
    ((augment A v d).det:ℝ) = (A.det:ℝ)*pivot A v d := by
  rw [← over_det,over_aug,augment_det (isUnit_iff_ne_zero.mp (over_unit ha)),over_det]
  rfl

theorem pivot_ne (ha : A.det ≠ 0) (hc : (augment A v d).det ≠ 0) :
    pivot A v d ≠ 0 := by
  intro h
  have he := det_pivot ha v d
  rw [h,mul_zero] at he
  exact hc (Int.cast_eq_zero.mp he)

theorem solved_tail (ha : A.det ≠ 0) (h : over (augment A v d) *ᵥ z = realVec Y) :
    rest z = (over A)⁻¹ *ᵥ realVec (rest Y) - topEntry z • ((over A)⁻¹ *ᵥ realVec v) := by
  rw [over_aug] at h
  have hh := augment_tail (B := over A) (y := realVec v) (a := (d:ℝ)) z
  rw [h] at hh
  change realVec (rest Y) = topEntry z • realVec v + over A *ᵥ rest z at hh
  rw [hh,mulVec_add,mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ (over_unit ha),
    one_mulVec,add_sub_cancel_left]

theorem solved_head (ha : A.det ≠ 0) (h : over (augment A v d) *ᵥ z = realVec Y) :
    pivot A v d * topEntry z = diff A v Y := by
  have hh := solved_tail ha h
  rw [over_aug] at h
  have ht := congrFun h (inl ())
  unfold rest at hh
  rw [augment_head,hh,dotProduct_sub,dotProduct_smul,smul_eq_mul] at ht
  change (d:ℝ)*topEntry z + (pair A v (rest Y) - topEntry z * pair A v v) =
    ((topEntry Y:ℤ):ℝ) at ht
  rw [pivot,diff,← ht]
  ring

end Bernoulli.Reverse
