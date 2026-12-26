module

public import Bernoulli.TriangleForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the parameters of every integral extension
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

variable {E : Mat (Unit ⊕ I)} {a x : I → ℤ} {d : ℤ}

theorem Fits.lower (f : Fits (augment A x d) m L) :
    Fits A (Index (drop L)) (drop L) ∧ Index (drop L) * step L = m := by
  have ht := f.full.step
  have : NeZero (step L) := ⟨ht.ne'⟩
  obtain ⟨R,hR,eR⟩ := f.full.drop.basis
  obtain ⟨a,ha⟩ := basis_lift eR
  have hdet := grid_index hR
  rw [eR] at hdet
  have hft := f
  rw [← ha] at hft
  obtain ⟨E,hs,he⟩ := hft.form
  have hD := congrArg Matrix.toBlocks₂₂ he
  rw [old_block] at hD
  have hsym : E.toBlocks₂₂ᵀ = E.toBlocks₂₂ := congrArg Matrix.toBlocks₂₂ hs
  refine ⟨⟨⟨R,E.toBlocks₂₂,f.full.drop.finite_index,hdet,hsym,hD⟩,eR⟩,?_⟩
  have hT : (triangle R (rep a) (step L)).det ≠ 0 := by
    apply Int.natAbs_pos.mp
    rw [triangle_det]
    exact Nat.mul_pos ht (Int.natAbs_pos.mpr hR)
  rw [mul_comm,← hdet,← triangle_det (rep a),grid_index hT,hft.index]

theorem Fits.recover (f : Fits (augment A x d) m L) (C : Chart A h)
    (hC : grid C.R = drop L) [NeZero (step L)] :
    ∃ a : I → ZMod (step L), C.Pass (step L) (rep a) x d ∧
      grid (triangle C.R (rep a) (step L)) = L := by
  obtain ⟨a,ha⟩ := basis_lift hC
  refine ⟨a,?_,ha⟩
  rw [← ha] at f
  obtain ⟨E,hs,he⟩ := f.form
  have hD := congrArg Matrix.toBlocks₂₂ he
  rw [old_block] at hD
  have hEq : C.D = E.toBlocks₂₂ := cancel_congr C.inv (C.matrix.symm.trans hD)
  refine ⟨E.col (inl ()) ∘ inr, E (inl ()) (inl ()),?_,?_⟩
  · rw [hEq]
    exact cross_block he
  rw [hEq]
  exact head_block hs he

end Bernoulli.Frame
