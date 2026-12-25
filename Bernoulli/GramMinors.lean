module

public import Bernoulli.GridPacking
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gram determinants from coordinate projections

The principal-minor expansion and the identity interchanging the
two factors in det(1+AB) give a convenient form of Cauchy-Binet.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Finset Polynomial

variable {I D R : Type} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D] [CommRing R]

theorem full_minor (M : Matrix D D R) :
    (det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card D) = M.det := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors]
  have he : (univ : Finset D).powersetCard (Fintype.card D) = {univ} := by
    ext s
    rw [mem_powersetCard,mem_singleton]
    exact ⟨fun h => eq_of_subset_of_card_le h.1 (by rw [h.2,card_univ]),
      fun h => by rw [h]; exact ⟨Subset.rfl,card_univ⟩⟩
  rw [he,sum_singleton]
  let e : (univ : Finset D) ≃ D :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  exact det_submatrix_equiv_self e M

theorem gram_minors (B : Matrix I D R) :
    (Bᵀ * B).det = ∑ s ∈ (univ : Finset I).powersetCard (Fintype.card D),
      ((B * Bᵀ).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det := by
  rw [← full_minor,← coeff_det_one_add_X_smul_eq_sum_minors,Matrix.map_mul,
    Matrix.map_mul,← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]

omit [Fintype I] in
theorem gram_minor_eq_sq (B : Matrix I D R) (s : Finset I) (e : D ≃ s) :
    ((B * Bᵀ).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det =
      (B.submatrix (Subtype.val ∘ e) id).det ^ 2 := by
  rw [← det_submatrix_equiv_self e,submatrix_submatrix]
  let C := B.submatrix (Subtype.val ∘ e) id
  have he : (B * Bᵀ).submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) = C * Cᵀ := by
    ext i j
    simp [Matrix.mul_apply,C]
  rw [he,det_mul,det_transpose,sq]

theorem gram_minors_bound (B : Matrix I D ℤ) {P : ℕ}
    (h : ∀ u : D → I, (B.submatrix u id).det.natAbs ≤ P) :
    (Bᵀ * B).det ≤ ((Fintype.card I).choose (Fintype.card D):ℤ) * (P:ℤ)^2 := by
  rw [gram_minors]
  let S := (univ : Finset I).powersetCard (Fintype.card D)
  have he : ∑ _s ∈ S, (P:ℤ)^2 = ((Fintype.card I).choose (Fintype.card D):ℤ) * (P:ℤ)^2 := by
    rw [sum_const,nsmul_eq_mul,show S.card = _ from card_powersetCard _ _,card_univ]
  rw [← he]
  apply sum_le_sum
  intro s hs
  have hs' : Fintype.card D = Fintype.card s := by
    rw [Fintype.card_coe,(mem_powersetCard.mp hs).2]
  let e := Fintype.equivOfCardEq hs'
  rw [gram_minor_eq_sq B s e]
  have ht := h (Subtype.val ∘ e)
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (Int.natCast_nonneg P),← Int.natCast_natAbs]
                         exact_mod_cast ht)

end Bernoulli.Parity
