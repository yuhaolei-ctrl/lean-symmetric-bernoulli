module

public import Bernoulli.BorderCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional bins for a rank-one contribution
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

variable {r s t : ℝ}

def bins (m : ℕ) := box (4*m+1)

theorem bin_card (m : ℕ) : #(bins m) = 8*m+3 := by
  rw [bins,card_box]
  omega

noncomputable def bin (m : ℕ) (r : ℝ) (hr : |r| ≤ m) : bins m := by
  refine ⟨⌊4*r⌋, mem_box.mpr ?_⟩
  have hu : |(⌊4*r⌋:ℝ)| ≤ 4*m+1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,
      Int.floor_le (4*r),Int.lt_floor_add_one (4*r)]
  rw [← Int.cast_le (R := ℝ),Int.cast_abs]
  push_cast
  exact hu

theorem bin_close {hr : |r| ≤ m} {hs : |s| ≤ m} (he : bin m r hr = bin m s hs) :
    |r-s| ≤ 1/4 := by
  have h : ⌊4*r⌋ = ⌊4*s⌋ := congrArg Subtype.val he
  have hc : (⌊4*r⌋:ℝ) = (⌊4*s⌋:ℝ) := by rw [h]
  rw [abs_le]
  constructor <;> linarith only [hc,Int.floor_le (4*r),Int.floor_le (4*s),
    Int.lt_floor_add_one (4*r),Int.lt_floor_add_one (4*s)]

theorem bin_rank_one {P : Matrix J J ℝ} {f : J → ℝ}
    (h : ∀ i j, P i j = f i*f j/t)
    (hh : ∀ i, |P i i| ≤ (m:ℝ)^2) :
    ∃ e : J → bins m, ∀ i j k, e i = e j → e i = e k →
      |mixed P i j k k| ≤ 1/2 := by
  let z (i : J) := f i * √|t⁻¹|
  have hz (i : J) : |z i| ≤ m := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold z
    rw [sq_abs,mul_pow,sq_sqrt (abs_nonneg _)]
    have ht := hh i
    rw [h,div_eq_mul_inv,abs_mul,← sq,abs_of_nonneg (sq_nonneg _)] at ht
    exact ht
  refine ⟨fun i => bin m (z i) (hz i),fun i j k hij hik => ?_⟩
  have he : |mixed P i j k k| = |z i-z k| * |z j-z k| := by
    rw [← abs_mul]
    simp only [z,← sub_mul]
    rw [mul_mul_mul_comm,← sq (√_),sq_sqrt (abs_nonneg _),abs_mul,abs_abs]
    rw [mixed,h,h,h,h,show f i*f j/t - f i*f k/t - (f k*f j/t - f k*f k/t) =
      (f i-f k) * (f j-f k) * t⁻¹ by ring,abs_mul]
  rw [he]
  exact (mul_le_mul (bin_close hik) (bin_close (hij.symm.trans hik)) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

end Bernoulli.Reverse
