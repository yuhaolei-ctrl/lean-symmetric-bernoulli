module

public import Bernoulli.GridAppend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Gram determinant ratio is a least squared distance
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem normal_min {A : Matrix I D ℝ} {v : I → ℝ} {c : D → ℝ}
    (hc : (Aᵀ*A) *ᵥ c = Aᵀ *ᵥ v) (x : D → ℝ) :
    (v-A *ᵥ c) ⬝ᵥ (v-A *ᵥ c) ≤ (v-A *ᵥ x) ⬝ᵥ (v-A *ᵥ x) := by
  let w := v-A *ᵥ c
  let z := A *ᵥ (c-x)
  have hw : Aᵀ *ᵥ w = 0 := by
    rw [show w = _ from rfl,mulVec_sub,mulVec_mulVec,hc,sub_self]
  have hz : z ⬝ᵥ w = 0 := by
    rw [show z = _ from rfl,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hw,zero_dotProduct]
  have hn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have he : v - A *ᵥ x = w + z := by
    unfold w z
    rw [mulVec_sub]
    abel
  rw [he,add_dotProduct,dotProduct_add,dotProduct_add,hz,dotProduct_comm w z,hz,
    add_zero,zero_add]
  exact le_add_of_nonneg_right hn

theorem gram_extension (A : Matrix I D ℝ) (v : I → ℝ) (h : 0 < (Aᵀ*A).det) :
    ∃ c : D → ℝ,
      ((extendCol A v)ᵀ * extendCol A v).det =
        (Aᵀ * A).det * ((v-A *ᵥ c) ⬝ᵥ (v-A *ᵥ c)) ∧
      ∀ x : D → ℝ, (v-A *ᵥ c) ⬝ᵥ (v-A *ᵥ c) ≤ (v-A *ᵥ x) ⬝ᵥ (v-A *ᵥ x) := by
  let G := Aᵀ * A
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr h.ne'
  let := invertibleOfIsUnitDet G hu
  let c := G⁻¹ *ᵥ (Aᵀ *ᵥ v)
  have hc : (Aᵀ*A) *ᵥ c = Aᵀ *ᵥ v := by
    change G *ᵥ (G⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec]
  refine ⟨c,?_,normal_min hc⟩
  have ht : (A *ᵥ c) ⬝ᵥ (v - A *ᵥ c) = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,mulVec_sub,mulVec_mulVec,hc,
      sub_self,zero_dotProduct]
  rw [sub_dotProduct,ht,sub_zero,dotProduct_sub,extendCol,transpose_fromCols,
    fromRows_mul_fromCols,det_fromBlocks₁₁,invOf_eq_nonsing_inv,
    det_unique (n := Unit),Matrix.sub_apply]
  rw [show v ⬝ᵥ A *ᵥ c = ((v ᵥ* A) ᵥ* G⁻¹) ⬝ᵥ (Aᵀ *ᵥ v) by
    unfold c; rw [dotProduct_mulVec,dotProduct_mulVec]]
  rfl

variable {U V : Grid I} {v : I → ℤ}

theorem extension_le (h : U ≤ V) (f : (I → ℤ) →ₗ[ℤ] ℤ)
    (hf : V ≤ LinearMap.ker f) (hv : f v ≠ 0) :
    sqvol (grow V v) * sqvol U ≤ sqvol (grow U v) * sqvol V := by
  let e := finBasis ℤ U
  let b := finBasis ℤ V
  let A := (frame e).map (Int.castRingHom ℝ)
  let B := (frame b).map (Int.castRingHom ℝ)
  have ha : 0 < (Aᵀ*A).det := (real_frame_det e).symm ▸ (Int.cast_pos.mpr (sqvol_pos U))
  have hb : 0 < (Bᵀ*B).det := (real_frame_det b).symm ▸ (Int.cast_pos.mpr (sqvol_pos V))
  obtain ⟨x,hx,_⟩ := gram_extension A (realVec v) ha
  obtain ⟨y,hy,hy'⟩ := gram_extension B (realVec v) hb
  obtain ⟨C,hC⟩ := frame_factor h e b
  change A = B * C at hC
  have hm := hy' (C *ᵥ x)
  rw [mulVec_mulVec,← hC] at hm
  rw [show _ = _ from real_grow_det e f (h.trans hf) hv,real_frame_det e] at hx
  rw [show _ = _ from real_grow_det b f hf hv,real_frame_det b] at hy
  have hh : (sqvol (grow V v):ℝ) * sqvol U ≤ (sqvol (grow U v):ℝ) * sqvol V := by
    rw [hx,hy]
    have hp := mul_le_mul_of_nonneg_left hm (mul_nonneg
      (Int.cast_pos.mpr (sqvol_pos U) : (0:ℝ) < sqvol U).le (Int.cast_pos.mpr (sqvol_pos V)).le)
    linarith only [hp]
  exact_mod_cast hh

end Bernoulli.Parity
