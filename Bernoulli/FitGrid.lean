module

public import Bernoulli.FullGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the row basis of a factorization
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

theorem cancel_factor (hr : R.det ≠ 0) (he : R * S = R * A) : S = A := by
  ext i j
  exact congrFun (int_injective hr (show R *ᵥ S.col j = R *ᵥ A.col j from
    congrArg (fun B : Mat I => B.col j) he)) i

theorem cancel_congr (hr : R.det ≠ 0) (he : Rᵀ * S * R = Rᵀ * A * R) : S = A := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc] at he
  have hp : Rᵀ.det ≠ 0 := by rwa [det_transpose]
  have h := congrArg Matrix.transpose (cancel_factor hp he)
  rw [transpose_mul,transpose_mul] at h
  exact transpose_injective (cancel_factor hp h)

def Fits (A : Mat I) (h : ℕ) (G : Parity.Grid I) :=
  ∃ C : Chart A h, grid C.R = G

theorem Fits.full (f : Fits A h G) : Full G := by
  obtain ⟨C,rfl⟩ := f
  exact C.full

theorem Fits.index (f : Fits A h G) : Index G = h := by
  obtain ⟨C,rfl⟩ := f
  exact C.index

theorem Fits.pos (f : Fits A h G) : 0 < h := by
  obtain ⟨C,rfl⟩ := f
  exact C.pos

theorem Fits.form (f : Fits A h (grid R)) : ∃ D : Mat I, Dᵀ = D ∧ A = Rᵀ * D * R := by
  obtain ⟨C,hC⟩ := f
  obtain ⟨U,hU⟩ := grid_le_factor hC.le
  refine ⟨Uᵀ * C.D * U,?_,?_⟩
  · rw [transpose_mul,transpose_mul,transpose_transpose,C.symm,Matrix.mul_assoc]
  refine C.matrix.trans ?_
  rw [hU,transpose_mul]
  simp only [Matrix.mul_assoc]

noncomputable def Fits.chart (f : Fits A h G) : Chart A h := f.choose

theorem Fits.eq_grid (f : Fits A h G) : grid f.chart.R = G := f.choose_spec

end Bernoulli.Frame
