module

public import Bernoulli.ResidueAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral factorizations of a symmetric form and their index
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

abbrev Mat (I : Type) := Matrix I I ℤ

def grid (R : Mat I) := LinearMap.range Rᵀ.toLin'

structure Chart (A : Mat I) (h : ℕ) where
  R : Mat I
  D : Mat I
  pos : 0 < h
  det : R.det.natAbs = h
  symm : Dᵀ = D
  matrix : A = Rᵀ * D * R

variable {A : Mat I}

namespace Chart

variable (C : Chart A h)

theorem inv : C.R.det ≠ 0 := Int.natAbs_pos.mp (C.det.symm ▸ C.pos)

theorem inj : Function.Injective C.Rᵀ.mulVec := int_injective (by rw [det_transpose]; exact C.inv)

theorem index : Index (grid C.R) = h := by
  have hx := det_index (M := C.Rᵀ) (by rw [det_transpose]; exact C.inv)
  rw [det_transpose,C.det] at hx
  exact hx.symm

theorem hits (u : I → ℤ) : ∃ v, C.Rᵀ *ᵥ v = (h:ℤ) • u := by
  have he : (h:ℤ) • u ∈ grid C.R := by
    have hp : 0 < Nat.card ((I → ℤ) ⧸ grid C.R) :=
      (show 0 < Index (grid C.R) by rw [C.index]; exact C.pos)
    have : Finite ((I → ℤ) ⧸ grid C.R) := Nat.finite_of_card_ne_zero hp.ne'
    refine (Quotient.mk_eq_zero _).mp ?_
    change (grid C.R).mkQ ((h:ℤ) • u) = 0
    rw [map_smul,natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard _).trans (dvd_of_eq C.index))
  exact he

theorem enlarged (t : ℕ) (ht : 0 < t) :
    Index (LinearMap.range ((t:ℤ) • C.Rᵀ).toLin') = t^Fintype.card I * h := by
  have he : ((t:ℤ) • C.Rᵀ).det.natAbs = t^Fintype.card I * h := by
    rw [det_smul,det_transpose,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,C.det]
  have hp : 0 < ((t:ℤ) • C.Rᵀ).det.natAbs := by rw [he]; exact Nat.mul_pos (by positivity) C.pos
  exact (det_index (Int.natAbs_pos.mp hp)).symm.trans he

end Chart

end Bernoulli.Frame
