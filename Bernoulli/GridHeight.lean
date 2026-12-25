module

public import Bernoulli.GridBasis
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Squared covolume of an integer lattice

The Gram determinant is positive and independent of the integral basis.
For a full rank sublattice the ratio is the square of a determinant.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D E : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
  {L : Grid I}

theorem gram_pos (B : Matrix I D ℤ) (h : Function.Injective B.mulVec) :
    0 < (Bᵀ * B).det := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.det_pos (Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_conjTranspose_mul_self B) ?_)
  intro z hz
  have h1 : B *ᵥ z ≠ 0 := fun he => hz (h (he.trans (mulVec_zero B).symm))
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star,star_trivial]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((B *ᵥ z) i))
    (Ne.symm fun he => h1 (dotProduct_self_eq_zero.mp he))

noncomputable def sqvol (L : Grid I) : ℤ :=
  let B := frame (finBasis ℤ L)
  (Bᵀ * B).det

theorem sqvol_pos (L : Grid I) : 0 < sqvol L := gram_pos _ (frame_injective _)

theorem gram_change (B : Matrix I D ℤ) (A : Matrix D D ℤ) :
    ((B*A)ᵀ * (B*A)).det = (Bᵀ * B).det * A.det^2 := by
  rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᵀ,det_mul,
    det_mul,det_transpose]
  ring

theorem gram_reindex (B : Matrix I D ℤ) (u : E ≃ D) :
    ((B.submatrix id u)ᵀ * B.submatrix id u).det = (Bᵀ * B).det := by
  rw [transpose_submatrix]
  change ((Bᵀ.submatrix u (Equiv.refl I)) * B.submatrix (Equiv.refl I) u).det = _
  rw [submatrix_mul_equiv,det_submatrix_equiv_self]

omit [Fintype I] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem factor_frame (e : Basis D ℤ L) (B : Matrix I E ℤ) (h : ∀ j, B.col j ∈ L) :
    ∃ C : Matrix D E ℤ, B = frame e * C := by
  let C : Matrix D E ℤ := Matrix.of fun i j => e.equivFun ⟨B.col j,h j⟩ i
  refine ⟨C,?_⟩
  ext i j
  exact (congrFun (frame_apply e ⟨B.col j,h j⟩) i).symm

theorem gram_factor (e : Basis D ℤ L) (B : Matrix I E ℤ) (h : ∀ j, B.col j ∈ L)
    (hc : Fintype.card E = Fintype.card D) :
    ∃ a : ℤ, (Bᵀ * B).det = ((frame e)ᵀ * frame e).det * a^2 := by
  let u := Fintype.equivOfCardEq hc.symm
  obtain ⟨C,hC⟩ := factor_frame e (B.submatrix id u) (fun j => h (u j))
  exact ⟨C.det,by rw [← gram_reindex B u,hC,gram_change]⟩

theorem gram_le (e : Basis D ℤ L) (B : Matrix I E ℤ) (h : ∀ j, B.col j ∈ L)
    (hc : Fintype.card E = Fintype.card D) (hb : Function.Injective B.mulVec) :
    ((frame e)ᵀ * frame e).det ≤ (Bᵀ * B).det := by
  obtain ⟨a,ha⟩ := gram_factor e B h hc
  have hp := gram_pos B hb
  rw [ha] at hp ⊢
  have h1 : 1 ≤ a^2 := by
    have := sq_nonneg a
    have hn : a^2 ≠ 0 := fun he => by rw [he,mul_zero] at hp; omega
    omega
  exact le_mul_of_one_le_right (gram_pos _ (frame_injective _)).le h1

theorem frame_sqvol (e : Basis D ℤ L) : ((frame e)ᵀ * frame e).det = sqvol L := by
  let b := finBasis ℤ L
  have hc : Fintype.card D = Fintype.card (Fin (finrank ℤ L)) := by
    rw [Fintype.card_fin,finrank_eq_card_basis e]
  exact le_antisymm (gram_le e (frame b) (fun j => (b j).property) hc.symm (frame_injective b))
    (gram_le b (frame e) (fun j => (e j).property) hc (frame_injective e))

end Bernoulli.Parity
