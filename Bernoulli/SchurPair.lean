module

public import Bernoulli.SplitPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur decomposition of the inverse pairing
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

theorem solved_dot (hs : Aᵀ = A) (ha : A.det ≠ 0) (h : over (augment A v d) *ᵥ z = realVec Y)
    (X : Unit ⊕ I → ℤ) :
    realVec X ⬝ᵥ z = pair A (rest X) (rest Y) + diff A v X * topEntry z := by
  rw [split_dot,solved_tail ha h,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  change ((topEntry X:ℤ):ℝ) * topEntry z +
    (pair A (rest X) (rest Y) - topEntry z * pair A (rest X) v) = _
  rw [diff,pair_symm hs v]
  ring

theorem solve (ha : A.det ≠ 0) (v : I → ℤ) :
    over A *ᵥ ((over A)⁻¹ *ᵥ realVec v) = realVec v := by
  rw [mulVec_mulVec,mul_nonsing_inv _ (over_unit ha),one_mulVec]

theorem schur (hs : Aᵀ = A) (ha : A.det ≠ 0) (hc : (augment A v d).det ≠ 0)
    (X Y : Unit ⊕ I → ℤ) :
    pair (augment A v d) X Y =
      pair A (rest X) (rest Y) + diff A v X * diff A v Y / pivot A v d := by
  have hy := solve hc Y
  have hh := solved_head ha hy
  rw [pair,solved_dot hs ha hy,← hh,mul_left_comm,mul_div_cancel_left₀ _ (pivot_ne ha hc)]

theorem schur_matrix (hs : Aᵀ = A) (ha : A.det ≠ 0) (hc : (augment A v d).det ≠ 0)
    (X : J → Unit ⊕ I → ℤ) :
    ∃ (Z : J → ℤ) (b : ℝ), (Matrix.of fun i j => pair (augment A v d) (X i) (X j)) =
      corrected A (fun i => rest (X i)) Z b := by
  choose Z hZ using fun i => diff_integer ha v (X i)
  refine ⟨Z,1 / ((A.det:ℝ)^2 * pivot A v d),?_⟩
  ext i j
  rw [of_apply,schur hs ha hc,corrected,of_apply,axis,hZ,hZ]
  have hn : (A.det:ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hp := pivot_ne ha hc
  field_simp

theorem compatible (hs : Aᵀ = A) (ha : A.det ≠ 0) (hc : (augment A v d).det ≠ 0)
    (L : Labels A g) (X : J → Unit ⊕ I → ℤ) (hh : ∀ i, Whole (pair (augment A v d) (X i) (X i))) :
    ∃ e : J → Code A g, ∀ i j k l, e i = e j → e i = e k → e i = e l →
      Whole (pair (augment A v d) (X i-X k) (X j-X l)) := by
  obtain ⟨Z,b,he⟩ := schur_matrix hs ha hc X
  have ht (i) : Whole (corrected A (fun i => rest (X i)) Z b i i) := by
    rw [← he,of_apply]
    exact hh i
  obtain ⟨e,hu⟩ := integral_rectangles hs ha L ht
  rw [← he] at hu
  refine ⟨e,fun i j k l hij hik hil => ?_⟩
  rw [← pair_mixed]
  exact hu i j k l hij hik hil

end Bernoulli.Reverse
