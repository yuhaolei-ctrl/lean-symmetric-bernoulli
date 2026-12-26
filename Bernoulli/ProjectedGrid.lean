module

public import Bernoulli.FitGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection away from a coordinate and its cyclic kernel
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

def headRow (I : Type) : Unit ⊕ I → ℤ := Sum.elim (fun _ => 1) 0

def drop (L : Parity.Grid (Unit ⊕ I)) : Parity.Grid I :=
  L.map (LinearMap.funLeft ℤ ℤ Sum.inr)

noncomputable def step (L : Parity.Grid (Unit ⊕ I)) : ℕ := addOrderOf (L.mkQ (headRow I))

omit [DecidableEq I] [Fintype I] in
theorem Full.drop (f : Full L) : Full (drop L) := by
  obtain ⟨k,hk,h⟩ := f
  exact ⟨k,hk,fun y => ⟨_,h (Sum.elim (fun _ => 0) y),rfl⟩⟩

theorem Full.step (f : Full L) : 0 < step L := by
  have : Finite ((Unit ⊕ I → ℤ) ⧸ L) := Nat.finite_of_card_ne_zero f.finite_index.ne'
  exact addOrderOf_pos _

omit [DecidableEq I] [Fintype I] in
theorem step_dvd (z : ℤ) : (step L:ℤ) ∣ z ↔ z • headRow I ∈ L := by
  rw [step,addOrderOf_dvd_iff_zsmul_eq_zero,← map_smul]
  exact Quotient.mk_eq_zero _

omit [DecidableEq I] [Fintype I] in
theorem split_zero {v : Unit ⊕ I → ℤ} (hv : v ∘ inr = 0) : v = v (inl ()) • headRow I := by
  funext i
  cases i with
  | inl j => exact (mul_one _).symm
  | inr j => exact (congrFun hv j).trans (mul_zero _).symm

omit [DecidableEq I] [Fintype I] in
theorem lift_row [NeZero (step L)] {v : I → ℤ} (hv : v ∈ drop L) :
    ∃ a : ZMod (step L), Sum.elim (fun _ : Unit => (a.val:ℤ)) v ∈ L := by
  obtain ⟨w,hw,rfl⟩ := hv
  let a : ZMod (step L) := w (inl ())
  have hd : (step L:ℤ) ∣ (a.val:ℤ) - w (inl ()) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨a,?_⟩
  convert L.add_mem hw ((step_dvd _).mp hd) using 1
  funext i
  cases i with
  | inl j => exact (by change _ = w (inl ()) + _ * (1:ℤ); rw [mul_one,add_sub_cancel]; rfl)
  | inr j => exact (by change _ = w (inr j) + _ * (0:ℤ); rw [mul_zero,add_zero]; rfl)

end Bernoulli.Frame
