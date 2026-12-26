module

public import Bernoulli.PrimeMass
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring the row grid through a quotient of prescribed order
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

theorem Full.intermediate (f : Full G) (hd : h ∣ Index G) :
    ∃ H, G ≤ H ∧ Index H = h := by
  let Y := (I → ℤ) ⧸ G
  have : Finite Y := Nat.finite_of_card_ne_zero f.finite_index.ne'
  have ht : h ∣ Nat.card (Multiplicative Y) := hd.trans (dvd_of_eq
    (Nat.card_congr Multiplicative.ofAdd))
  obtain ⟨K,hk,_⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card ht
  let U : AddSubgroup Y := Subgroup.toAddSubgroup' K
  let T := U.comap G.mkQ.toAddMonoidHom
  refine ⟨AddSubgroup.toIntSubmodule T,?_,?_⟩
  · intro x hx
    change G.mkQ x ∈ U
    rw [show G.mkQ x = 0 from (Quotient.mk_eq_zero _).mpr hx]
    exact U.zero_mem
  change T.index = h
  exact (U.index_comap_of_surjective (f := G.mkQ.toAddMonoidHom)
    G.mkQ_surjective).trans hk

omit [DecidableEq I] [Fintype I] in
theorem Full.mono (f : Full G) (hg : G ≤ H) : Full H := by
  obtain ⟨d,hd,h⟩ := f
  exact ⟨d,hd,fun x => hg (h x)⟩

theorem Fits.enlarge (f : Fits A m G) (hg : G ≤ H) : Fits A (Index H) H := by
  have he := f.full.mono hg
  obtain ⟨R,hR,rfl⟩ := he.basis
  obtain ⟨C,rfl⟩ := f
  obtain ⟨U,hU⟩ := grid_le_factor hg
  refine ⟨⟨R,Uᵀ * C.D * U,he.finite_index,grid_index hR,?_,?_⟩,rfl⟩
  · rw [transpose_mul,transpose_mul,transpose_transpose,C.symm,Matrix.mul_assoc]
  refine C.matrix.trans ?_
  rw [hU,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Fits.divisor (f : Fits A m G) (hd : h ∣ m) : ∃ H, G ≤ H ∧ Fits A h H := by
  obtain ⟨H,hg,hh⟩ := f.full.intermediate (hd.trans (dvd_of_eq f.index.symm))
  exact ⟨H,hg,hh ▸ f.enlarge hg⟩

end Bernoulli.Frame
