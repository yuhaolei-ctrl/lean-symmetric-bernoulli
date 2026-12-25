module

public import Bernoulli.InverseAtom

/-!
# Bordering a symmetric matrix over a field

If the new column has nonzero pairing with the old kernel, deletion
of the first coordinate embeds the new kernel strictly into the old one.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Module

variable {K ι : Type} [Field K]

def augment {K : Type} (B : Matrix ι ι K) (y : ι → K) (a : K) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K :=
  fromBlocks (of fun _ _ => a) (of fun _ i => y i) (of fun i _ => y i) B

variable [Fintype ι] {B : Matrix ι ι K} {y : ι → K} {a : K}

noncomputable def defect (B : Matrix ι ι K) := finrank K (LinearMap.ker B.mulVecLin)

theorem rank_defect (B : Matrix ι ι K) : B.rank + defect B = Fintype.card ι :=
  B.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi K)

theorem defect_le (B : Matrix ι ι K) : defect B ≤ Fintype.card ι := by
  have := rank_defect B
  omega

theorem defect_relabel {κ : Type} [Fintype κ] (e : κ ≃ ι) (B : Matrix ι ι K) :
    defect (B.submatrix e e) = defect B := by
  have h := rank_defect (B.submatrix e e)
  rw [rank_submatrix,Fintype.card_congr e] at h
  exact Nat.add_left_cancel (h.trans (rank_defect B).symm)

theorem defect_pos [DecidableEq ι] : 0 < defect B ↔ B.det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff,defect,finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v.val,fun e => hv (Subtype.ext e),v.property⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨⟨v,h⟩,fun e => hv (congrArg (fun u : LinearMap.ker B.mulVecLin => u.val) e)⟩

theorem augment_det [DecidableEq ι] (hB : B.det ≠ 0) (y : ι → K) (a : K) :
    (augment B y a).det = B.det * (a - y ⬝ᵥ B⁻¹ *ᵥ y) := by
  let := invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hB)
  rw [augment,det_fromBlocks₂₂,invOf_eq_nonsing_inv,det_unique (n := Unit),Matrix.sub_apply,
    of_apply,dotProduct_mulVec]
  rfl

theorem augment_head (z : Unit ⊕ ι → K) :
    (augment B y a *ᵥ z) (inl ()) = a * z (inl ()) + y ⬝ᵥ (z ∘ inr) := by
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  rfl

theorem augment_tail (z : Unit ⊕ ι → K) :
    (augment B y a *ᵥ z) ∘ inr = z (inl ()) • y + B *ᵥ (z ∘ inr) := by
  funext i
  change (augment B y a *ᵥ z) (inr i) = _
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm (z (inl ()))]
  rfl

theorem augment_null (hs : Bᵀ = B) {v : ι → K} (hv : B *ᵥ v = 0) (hy : y ⬝ᵥ v ≠ 0)
    {z : Unit ⊕ ι → K} (hz : augment B y a *ᵥ z = 0) :
    z (inl ()) = 0 ∧ B *ᵥ (z ∘ inr) = 0 ∧ y ⬝ᵥ (z ∘ inr) = 0 := by
  have ht := augment_tail (B := B) (y := y) (a := a) z
  rw [hz] at ht
  have he : v ⬝ᵥ B *ᵥ (z ∘ inr) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,hs,hv,zero_dotProduct]
  have h := congrArg (fun w => v ⬝ᵥ w) ht
  change v ⬝ᵥ (0 : ι → K) = v ⬝ᵥ (_ + _) at h
  rw [dotProduct_zero,dotProduct_add,he,add_zero,dotProduct_smul,smul_eq_mul,dotProduct_comm] at h
  have h0 := (mul_eq_zero.mp h.symm).resolve_right hy
  have hh := congrFun hz (inl ())
  rw [augment_head,h0,mul_zero,zero_add] at hh
  rw [h0,zero_smul,zero_add] at ht
  exact ⟨h0,ht.symm,hh⟩

theorem augment_drop (hs : Bᵀ = B) {v : ι → K} (hv : B *ᵥ v = 0) (hy : y ⬝ᵥ v ≠ 0) (a : K) :
    defect (augment B y a) < defect B := by
  let N := LinearMap.ker (augment B y a).mulVecLin
  let M := LinearMap.ker B.mulVecLin
  have h (z : N) := augment_null hs hv hy (a := a) (z := z.val) z.property
  let f : N →ₗ[K] M :=
    { toFun := fun z => ⟨z.val ∘ inr,(h z).2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    funext i
    rcases i with ⟨⟨⟩⟩ | i
    · rw [(h z).1,(h w).1]
    · exact congrFun (congrArg (fun t : M => t.val) he) i
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) ?_
  intro he
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
    (⟨v,hv⟩ : M)
  have he' : z.val ∘ inr = v := congrArg (fun t : M => t.val) hz
  exact hy (he' ▸ (h z).2.2)

end Bernoulli
