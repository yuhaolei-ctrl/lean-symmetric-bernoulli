module

public import Bernoulli.ManyPairings
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Replacing an integer lattice by a saturated one

A multiple of the orthogonal projection onto the complementary
space has integer coefficients. Its kernel gives an enlargement
of the same rank with no increase in squared covolume.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Submodule Module

variable {I : Type} {U V : Grid I}

def Separated (U : Grid I) :=
  ∀ x : I → ℤ, x ∉ U → ∃ f : (I → ℤ) →ₗ[ℤ] ℤ, U ≤ LinearMap.ker f ∧ f x ≠ 0

theorem ker_separated (p : (I → ℤ) →ₗ[ℤ] (I → ℤ)) : Separated (LinearMap.ker p) := by
  intro x hx
  change p x ≠ 0 at hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨(LinearMap.proj i).comp p,?_,hi⟩
  intro y hy
  exact congrFun (LinearMap.mem_ker.mp hy) i

variable [Fintype I]

theorem volume_mono (h : U ≤ V) (hr : finrank ℤ U = finrank ℤ V) : sqvol V ≤ sqvol U := by
  let b := finBasis ℤ U
  let e := finBasis ℤ V
  rw [← frame_sqvol b,← frame_sqvol e]
  exact gram_le e (frame b) (fun j => h (b j).property)
    (by rw [Fintype.card_fin,Fintype.card_fin,hr]) (frame_injective b)

theorem enlarge (U : Grid I) :
    ∃ V : Grid I, U ≤ V ∧ Separated V ∧ finrank ℤ V = finrank ℤ U ∧ sqvol V ≤ sqvol U := by
  classical
  let e := finBasis ℤ U
  let B := frame e
  let G := Bᵀ * B
  let P := G.det • (1 : Matrix I I ℤ) - B * G.adjugate * Bᵀ
  have hd : G.det ≠ 0 := (gram_pos _ (frame_injective e)).ne'
  have hP : P * B = 0 := by
    rw [show P = _ from rfl,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_assoc (B * G.adjugate)]
    change G.det • B - B * G.adjugate * G = 0
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,sub_self]
  let V := LinearMap.ker P.mulVecLin
  have h : U ≤ V := by
    intro v hv
    change P *ᵥ v = 0
    have he : v = B *ᵥ e.equivFun ⟨v,hv⟩ := (frame_apply e ⟨v,hv⟩).symm
    exact (congrArg P.mulVec he).trans (by rw [mulVec_mulVec,hP,zero_mulVec])
  have hB (x : V) : G.det • x.val = (B * G.adjugate) *ᵥ (Bᵀ *ᵥ x.val) := by
    have he : P *ᵥ x.val = 0 := x.property
    unfold P at he
    rw [sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero] at he
    exact he
  have hi : Function.Injective (Bᵀ.mulVecLin.comp V.subtype) := by
    intro x y he
    change Bᵀ *ᵥ x.val = Bᵀ *ᵥ y.val at he
    have he' := hB x
    rw [he,← hB y] at he'
    apply Subtype.ext
    exact funext fun i => mul_left_cancel₀ hd (congrFun he' i)
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at hr
  have hr' := le_antisymm hr (Submodule.finrank_mono h)
  exact ⟨V,h,ker_separated _,hr',volume_mono h hr'.symm⟩

end Bernoulli.Parity
