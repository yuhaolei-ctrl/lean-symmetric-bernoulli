module

public import Bernoulli.GridDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Projecting away one coordinate

Work in a fixed ambient space, setting the deleted coordinate to
zero. Restoring the entire axis preserves squared covolume.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I : Type} [DecidableEq I] {U V : Grid I} {j : I}

def axis (j : I) : I → ℤ := Pi.single j 1

def plane (j : I) : Grid I := LinearMap.ker (LinearMap.proj j)

def shadow (V : Grid I) (j : I) := grow V (axis j) ⊓ plane j

@[simp] theorem axis_at (j : I) : axis j j = 1 := Pi.single_eq_same _ _

theorem shadow_plane (V : Grid I) (j : I) : shadow V j ≤ plane j := inf_le_right

theorem grow_shadow (V : Grid I) (j : I) :
    grow (shadow V j) (axis j) = grow V (axis j) := by
  refine le_antisymm (sup_le (show shadow V j ≤ grow V (axis j) from inf_le_left)
    le_sup_right) ?_
  intro x hx
  have he : axis j ∈ grow V (axis j) :=
    mem_grow.mpr ⟨0,V.zero_mem,1,by simp⟩
  have hp : x - x j • axis j ∈ plane j := by
    change (x - x j • axis j) j = 0
    simp
  exact mem_grow.mpr ⟨x-x j • axis j,⟨Submodule.sub_mem _ hx (Submodule.smul_mem _ _ he),hp⟩,
    _,sub_add_cancel _ _⟩

variable [Fintype I]

theorem plane_rank (h : U ≤ plane j) :
    finrank ℤ (grow U (axis j)) = finrank ℤ U + 1 := by
  exact grow_rank (LinearMap.proj j) h (show axis j j ≠ 0 by simp)

theorem length_axis (j : I) : lengthSq (axis j) = 1 := by
  classical
  have he : realVec (axis j) = Pi.single j (1:ℝ) := by
    funext i
    by_cases h : i = j
    · subst i; simp [realVec]
    · simp [realVec,axis,Pi.single_eq_of_ne h]
  rw [lengthSq,he]
  simp

theorem plane_sqvol (h : U ≤ plane j) : sqvol (grow U (axis j)) = sqvol U := by
  let e := finBasis ℤ U
  let A := (frame e).map (Int.castRingHom ℝ)
  obtain ⟨c,hc,hm⟩ := grow_distance (v := axis j) e (LinearMap.proj j) h
    (show axis j j ≠ 0 by simp)
  let v := realVec (axis j) - A *ᵥ c
  have ha : v j = 1 := by
    have hh (i) : (e i).val j = 0 := h (e i).property
    simp [v,A,Matrix.mulVec,dotProduct,frame,hh,realVec]
  have hl : 1 ≤ v ⬝ᵥ v := by
    have ht := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [ha,mul_one] at ht
    exact ht
  have hu := hm 0
  rw [mulVec_zero,sub_zero] at hu
  change v ⬝ᵥ v ≤ lengthSq (axis j) at hu
  rw [length_axis] at hu
  change (sqvol (grow U (axis j)):ℝ) = (sqvol U:ℝ) * (v ⬝ᵥ v) at hc
  rw [le_antisymm hu hl,mul_one] at hc
  exact_mod_cast hc

theorem shadow_sqvol (V : Grid I) (j : I) :
    sqvol (grow V (axis j)) = sqvol (shadow V j) := by
  rw [← grow_shadow V j]
  exact plane_sqvol (shadow_plane V j)

theorem shadow_rank (V : Grid I) (j : I) :
    finrank ℤ (grow V (axis j)) = finrank ℤ (shadow V j) + 1 := by
  rw [← grow_shadow V j]
  exact plane_rank (shadow_plane V j)

end Bernoulli.Parity
