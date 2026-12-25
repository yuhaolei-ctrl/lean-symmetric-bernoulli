module

public import Bernoulli.GridClosure

/-!
# Splitting off one primitive coordinate

Use a generator of the image of a linear functional to split a
lattice over its intersection with a hyperplane.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D : Type} {V U : Grid I} {v : I → ℤ}

def grow (U : Grid I) (v : I → ℤ) : Grid I := U ⊔ span ℤ {v}

theorem mem_grow {x : I → ℤ} :
    x ∈ grow U v ↔ ∃ w ∈ U, ∃ z : ℤ, w + z • v = x := by
  rw [grow,Submodule.mem_sup]
  constructor
  · rintro ⟨w,hw,y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨w,hw,z,rfl⟩
  · rintro ⟨w,hw,z,rfl⟩
    exact ⟨w,hw,z • v,Submodule.mem_span_singleton.mpr ⟨z,rfl⟩,rfl⟩

theorem split_off (f : (I → ℤ) →ₗ[ℤ] ℤ) (h : ¬V ≤ LinearMap.ker f) :
    ∃ v : I → ℤ, f v ≠ 0 ∧ V = grow (V ⊓ LinearMap.ker f) v := by
  let A : Ideal ℤ := V.map f
  obtain ⟨v,hv,he⟩ := Submodule.IsPrincipal.generator_mem A
  have hh (x : I → ℤ) (hx : x ∈ V) : ∃ z : ℤ, f x = z • f v := by
    rw [he]
    exact (Submodule.IsPrincipal.mem_iff_eq_smul_generator A).mp ⟨x,hx,rfl⟩
  refine ⟨v,?_,le_antisymm ?_ ?_⟩
  · intro hz
    apply h
    intro x hx
    obtain ⟨z,hz'⟩ := hh x hx
    rw [hz,smul_zero] at hz'
    exact hz'
  · intro x hx
    obtain ⟨z,hz⟩ := hh x hx
    refine mem_grow.mpr ⟨x - z • v,⟨V.sub_mem hx (V.smul_mem z hv),?_⟩,z,sub_add_cancel _ _⟩
    change f (x-z • v) = 0
    rw [map_sub,map_smul,hz,sub_self]
  · exact sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))

def extendCol {R : Type} (B : Matrix I D R) (u : I → R) : Matrix I (D ⊕ Unit) R :=
  fromCols B (replicateCol Unit u)

variable [Fintype D] (e : Basis D ℤ U)

theorem extend_mul (B : Matrix I D ℤ) (z : D ⊕ Unit → ℤ) :
    extendCol B v *ᵥ z = B *ᵥ (z ∘ Sum.inl) + z (.inr ()) • v := by
  rw [extendCol,Matrix.fromCols_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec,dotProduct,mul_comm]

theorem grow_image :
    LinearMap.range (extendCol (frame e) v).mulVecLin = grow U v := by
  ext x
  rw [LinearMap.mem_range,mem_grow]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(e.equivFun.symm (z ∘ Sum.inl)).property,z (.inr ()),by
      rw [← frame_mul,← extend_mul]; rfl⟩
  · rintro ⟨w,hw,z,rfl⟩
    refine ⟨Sum.elim (e.equivFun ⟨w,hw⟩) (fun _ => z),?_⟩
    rw [Matrix.mulVecLin_apply,extend_mul]
    exact congrArg (fun y => y + z • v) (frame_apply e ⟨w,hw⟩)

theorem grow_injective (f : (I → ℤ) →ₗ[ℤ] ℤ) (h : U ≤ LinearMap.ker f) (hv : f v ≠ 0) :
    Function.Injective (extendCol (frame e) v).mulVec := by
  intro x y he
  rw [extend_mul,extend_mul] at he
  have hf (c : D → ℤ) : f (frame e *ᵥ c) = 0 := by
    rw [frame_mul]
    exact h (e.equivFun.symm c).property
  have hh := congrArg f he
  rw [map_add,map_add,hf,hf,map_smul,map_smul,zero_add,zero_add,smul_eq_mul,smul_eq_mul] at hh
  have hr := mul_right_cancel₀ hv hh
  rw [hr] at he
  have hl := frame_injective e (add_right_cancel he)
  funext j
  cases j with
  | inl j => exact congrFun hl j
  | inr j => exact hr

end Bernoulli.Parity
