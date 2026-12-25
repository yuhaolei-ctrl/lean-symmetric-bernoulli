module

public import Bernoulli.RestrictionTail

/-!
# An inverse quadratic form with a fixed input vector

A nonzero value forces a singularity after a rank-one shift. At zero,
the restriction to the orthogonal hyperplane is singular. These arguments
work also over a prime field, without positive definiteness.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Module

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The argument is fixed, the invertible matrix is sampled. -/
def FixedQuad (y : ι → K) (b : K) (D : Matrix ι ι K) : Prop :=
  D.det ≠ 0 ∧ y ⬝ᵥ D⁻¹ *ᵥ y = b

theorem FixedQuad.witness {y : ι → K} {b : K} {D : Matrix ι ι K}
    (h : FixedQuad y b D) (hy : y ≠ 0) :
    ∃ x ≠ (0 : ι → K), D *ᵥ x = y ∧ y ⬝ᵥ x = b := by
  have he : D *ᵥ D⁻¹ *ᵥ y = y := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1),one_mulVec]
  refine ⟨_,?_,he,h.2⟩
  intro hz
  rw [hz,mulVec_zero] at he
  exact hy he.symm

theorem FixedQuad.shift {y : ι → K} {b : K} {D : Matrix ι ι K}
    (h : FixedQuad y b D) (hy : y ≠ 0) (hb : b ≠ 0) :
    (D + -(b⁻¹ • vecMulVec y y)).det = 0 := by
  obtain ⟨x,hx,he,hd⟩ := h.witness hy
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hx,?_⟩
  rw [← sub_eq_add_neg,sub_mulVec,he,smul_mulVec,vecMulVec_mulVec,hd]
  funext i
  change y i - b⁻¹ * (y i * b) = 0
  rw [mul_comm (y i),← mul_assoc,inv_mul_cancel₀ hb,one_mul,sub_self]

theorem hyperplane_basis (hι : Fintype.card ι = n+1) {y : ι → K} (hy : y ≠ 0) :
    ∃ W : Matrix ι (Fin n) K, Function.Injective W.mulVec ∧ Wᵀ *ᵥ y = 0 ∧
      ∀ x : ι → K, y ⬝ᵥ x = 0 → ∃ u, W *ᵥ u = x := by
  let f : (ι → K) →ₗ[K] K :=
    { toFun := fun x => y ⬝ᵥ x
      map_add' := dotProduct_add y
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! he
    exact hy (funext he)
  have h1 : 0 < finrank K (LinearMap.range f) := by
    let v : ι → K := Pi.single i 1
    have hv : f v = y i := by change y ⬝ᵥ Pi.single i 1 = _; rw [dotProduct_single,mul_one]
    exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨y i,v,hv⟩,
      fun he => hi (congrArg (fun z : LinearMap.range f => z.val) he)⟩
  have h2 := (LinearMap.range f).finrank_le
  rw [finrank_self] at h2
  have hr := f.finrank_range_add_finrank_ker
  rw [finrank_pi,hι] at hr
  let e := LinearEquiv.ofFinrankEq (Fin n → K) (LinearMap.ker f) (by
    rw [finrank_pi,Fintype.card_fin]; omega)
  let g := (LinearMap.ker f).subtype.comp e.toLinearMap
  refine ⟨LinearMap.toMatrix' g,?_,?_,?_⟩
  · intro u v he
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
    exact e.injective (Subtype.ext he)
  · rw [mulVec_transpose]
    funext j
    have hz := (e (Pi.single j 1)).property
    change y ⬝ᵥ (fun i => LinearMap.toMatrix' g i j) = 0
    simp only [LinearMap.toMatrix'_apply]
    exact hz
  intro x hx
  obtain ⟨u,hu⟩ := e.surjective ⟨x,hx⟩
  exact ⟨u,(LinearMap.toMatrix'_mulVec _ _).trans
    (congrArg (fun z : LinearMap.ker f => z.val) hu)⟩

theorem FixedQuad.plane {y : ι → K} {D : Matrix ι ι K} (h : FixedQuad y 0 D)
    (hy : y ≠ 0) {W : Matrix ι (Fin n) K} (hw : Wᵀ *ᵥ y = 0)
    (hs : ∀ x, y ⬝ᵥ x = 0 → ∃ u, W *ᵥ u = x) :
    (restrictForm W D).det = 0 := by
  obtain ⟨x,hx,he,hd⟩ := h.witness hy
  obtain ⟨u,hu⟩ := hs x hd
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨u,fun hz => hx (by rw [← hu,hz,mulVec_zero]),?_⟩
  rw [restrictForm,← mulVec_mulVec,hu,← mulVec_mulVec,he,hw]

end Bernoulli
