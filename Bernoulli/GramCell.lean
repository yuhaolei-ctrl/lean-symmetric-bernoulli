module

public import Bernoulli.MeshCell
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Many points in a Euclidean ball of an integer lattice

Factor the Gram matrix into a square matrix and its transpose.
Applying the box estimate to that square matrix uses only the
intrinsic dimension. No regularity of the input basis is needed.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module
open scoped MatrixOrder

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D] {L : Grid I}

theorem gram_root (B : Matrix I D ℝ) : ∃ A : Matrix D D ℝ, Aᵀ * A = Bᵀ * B := by
  let G := Bᵀ * B
  have hp : 0 ≤ G := by
    unfold G
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self _).nonneg
  let A := CFC.sqrt G
  have hs : Aᴴ = A := (CFC.sqrt_nonneg G).posSemidef.isHermitian.eq
  refine ⟨A,?_⟩
  rw [← conjTranspose_eq_transpose_of_trivial,hs,← sq]
  exact CFC.sq_sqrt G

omit [DecidableEq D] in
theorem frame_length (e : Basis D ℤ L) {A : Matrix D D ℝ}
    (h : Aᵀ * A = ((frame e).map (Int.castRingHom ℝ))ᵀ * (frame e).map (Int.castRingHom ℝ))
    (x : D → ℤ) :
    lengthSq (e.equivFun.symm x).val = (A *ᵥ realVec x) ⬝ᵥ (A *ᵥ realVec x) := by
  let B := (frame e).map (Int.castRingHom ℝ)
  have he : realVec (e.equivFun.symm x).val = B *ᵥ realVec x := by
    rw [← frame_mul]
    funext i
    exact RingHom.map_mulVec (Int.castRingHom ℝ) (frame e) x i
  have hy (C : Matrix I D ℝ) (v : D → ℝ) :
      (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ ((Cᵀ * C) *ᵥ v) := by
    rw [← mulVec_mulVec,dotProduct_transpose_mulVec]
  rw [lengthSq,he,hy]
  change _ ⬝ᵥ ((Bᵀ * B) *ᵥ _) = _
  rw [show Bᵀ * B = Aᵀ * A from h.symm,← mulVec_mulVec,dotProduct_transpose_mulVec]

theorem cell_height (e : Basis D ℤ L) {A : Matrix D D ℝ}
    (h : Aᵀ * A = ((frame e).map (Int.castRingHom ℝ))ᵀ * (frame e).map (Int.castRingHom ℝ)) :
    A.det ≠ 0 ∧ Real.log (2*|A.det|) = Real.log 2 + logSq L / 2 := by
  have he : |A.det|^2 = (sqvol L:ℝ) := by
    rw [sq_abs,← real_frame_det e,← h,det_mul,det_transpose,sq]
  have hp : (0:ℝ) < sqvol L := Int.cast_pos.mpr (sqvol_pos L)
  have hn : A.det ≠ 0 := fun hz => by rw [hz,abs_zero] at he; nlinarith only [hp,he]
  refine ⟨hn,?_⟩
  rw [Real.log_mul (by norm_num) (abs_ne_zero.mpr hn),logSq,← he,Real.log_pow]
  push_cast
  ring

theorem grid_cell (L : Grid I) {R : ℕ} (hr : 0 < R) :
    ∃ (T : Type), Finite T ∧ Nonempty T ∧ ∃ v : T → L,
      Function.Injective v ∧
      (∀ t u, lengthSq (v t - v u).val ≤ finrank ℤ L * (2*(R:ℝ))^2) ∧
      finrank ℤ L * Real.log (R:ℝ) ≤ totalLog T + (Real.log 2 + logSq L / 2) := by
  let e := finBasis ℤ L
  obtain ⟨A,hA⟩ := gram_root ((frame e).map (Int.castRingHom ℝ))
  obtain ⟨hn,he⟩ := cell_height e hA
  obtain ⟨T,hT,hT',v,hi,hv,hl⟩ := real_cell hn hr
  rw [Fintype.card_fin,he] at hl
  refine ⟨T,hT,hT',e.equivFun.symm ∘ v,e.equivFun.symm.injective.comp hi,?_,hl⟩
  intro t u
  rw [Function.comp_apply,Function.comp_apply,← map_sub,frame_length e hA]
  let w := A *ᵥ realVec (v t - v u)
  have h (i) : w i * w i ≤ (2*(R:ℝ))^2 := by
    rw [← sq]
    exact sq_le_sq.mpr ((hv t u i).trans (le_abs_self _))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Bernoulli.Parity
