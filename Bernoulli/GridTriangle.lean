module

public import Bernoulli.ProjectedGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A triangular basis for the projection and its kernel
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Sum

variable {L : Parity.Grid (Unit ⊕ I)}

def triangle (R : Mat I) (a : I → ℤ) (t : ℕ) : Mat (Unit ⊕ I) :=
  Matrix.fromBlocks (of fun _ _ => (t:ℤ)) 0 (of fun i _ => a i) R

theorem triangle_det (a : I → ℤ) : (triangle R a t).det.natAbs = t * R.det.natAbs := by
  rw [triangle,det_fromBlocks_zero₁₂,det_unique,of_apply,Int.natAbs_mul,Int.natAbs_natCast]

omit [DecidableEq I] [Fintype I] in
theorem first_col (a : I → ℤ) :
    (triangle R a t)ᵀ.col (inl ()) = (t:ℤ) • headRow I := by
  funext i
  cases i with
  | inl j => exact (mul_one _).symm
  | inr j => exact (mul_zero _).symm

omit [DecidableEq I] in
theorem triangle_tail (a v : I → ℤ) :
    ((triangle R a t)ᵀ *ᵥ Sum.elim (fun _ => 0) v) ∘ inr = Rᵀ *ᵥ v := by
  funext i
  change ((triangle R a t)ᵀ *ᵥ Sum.elim (fun _ => 0) v) (inr i) = _
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,mul_zero,zero_add]
  rfl

theorem basis_lift [NeZero (step L)] (hr : grid R = drop L) :
    ∃ a : I → ZMod (step L), grid (triangle R (rep a) (step L)) = L := by
  have hh (i : I) : Rᵀ.col i ∈ drop L := hr ▸
    (show Rᵀ.col i ∈ grid R from ⟨_,mulVec_single_one Rᵀ i⟩)
  choose a ha using fun i => lift_row (hh i)
  let T := triangle R (rep a) (step L)
  refine ⟨a,?_⟩
  have he : (step L:ℤ) • headRow I ∈ L := (step_dvd _).mp (dvd_refl _)
  have hu : grid T ≤ L := by
    rw [grid,Matrix.range_toLin']
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | inl j => rwa [show Tᵀ.col (inl j) = _ from first_col _]
    | inr j =>
      have h : Tᵀ.col (inr j) = Sum.elim (fun _ => ((a j).val:ℤ)) (Rᵀ.col j) := by
        funext i
        cases i <;> rfl
      rw [h]
      exact ha j
  apply le_antisymm hu
  intro x hx
  have hv : x ∘ inr ∈ grid R := by rw [hr]; exact ⟨x,hx,rfl⟩
  obtain ⟨v,hv⟩ := hv
  let y := Tᵀ *ᵥ Sum.elim (fun _ => 0) v
  have hy : y ∈ grid T := ⟨_,rfl⟩
  have hz : (x-y) ∘ inr = 0 := by
    have hc : y ∘ inr = x ∘ inr := (triangle_tail _ _).trans hv
    exact sub_eq_zero.mpr hc.symm
  have hxy := split_zero hz
  obtain ⟨k,hk⟩ := (step_dvd (L := L) ((x-y) (inl ()))).mpr
    (hxy ▸ L.sub_mem hx (hu hy))
  suffices x-y ∈ grid T from (grid T).sub_mem_iff_left hy |>.mp this
  rw [hxy,hk,mul_comm,mul_smul,← first_col (R := R) (rep a)]
  exact (grid T).smul_mem k ⟨_,mulVec_single_one Tᵀ _⟩

end Bernoulli.Frame
