module

public import Bernoulli.SmallPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A small-index record for an integral extension
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

variable {P K M p : ℕ}

theorem Fits.relative (f : Fits A m G) (e : Fits A h H) (hg : G ≤ H)
    (eq : m = h*t) : ∀ y ∈ H, (t:ℤ) • y ∈ G := by
  obtain ⟨C,rfl⟩ := f
  obtain ⟨B,rfl⟩ := e
  obtain ⟨U,hU⟩ := grid_le_factor hg
  have ht : U.det.natAbs = t := by
    apply Nat.eq_of_mul_eq_mul_right B.pos
    rw [← B.det,← Int.natAbs_mul,← det_mul,← hU,C.det,eq,mul_comm t,B.det]
  have hp : 0 < t := Nat.pos_of_ne_zero (fun h => C.pos.ne' (by rw [eq,h,mul_zero]))
  have hi := Int.natAbs_pos.mp (ht.symm ▸ hp)
  rw [hU]
  rintro _ ⟨x,rfl⟩
  have hh := grid_index hi
  rw [ht] at hh
  have hx : (t:ℤ) • x ∈ grid U := hh.symm ▸ annihilate (hh ▸ hp) x
  obtain ⟨v,hv⟩ := hx
  refine ⟨v,?_⟩
  rw [toLin'_apply,toLin'_apply,transpose_mul,← mulVec_mulVec]
  rw [toLin'_apply] at hv
  rw [hv,mulVec_smul]

structure Record (P : ℕ) (G H : Parity.Grid I) : Prop where
  incl : G ≤ H
  lift : ∃ t : ℕ, Rough P t ∧ ∀ y ∈ H, (t:ℤ) • y ∈ G
  mark : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ Index G → p ∣ Index H

theorem Fits.record (f : Fits A m G) (hk : 1 < K) (hP : K*P ≤ M) (hk' : K ≤ M)
    (hno : ¬LargeIndex K M A) :
    ∃ H, Fits A (Index H) H ∧ Index H ∈ Icc 1 M ∧ Record P G H := by
  obtain ⟨h,t,eq,hs,hr⟩ := split_primes P f.pos
  have hd : h ∣ m := ⟨t,eq⟩
  obtain ⟨H,hg,hH⟩ := f.divisor hd
  have hc : h < K := by
    by_contra! hh
    obtain ⟨d,hd,h₁,h₂⟩ := hs.crossing hH.pos hk hh
    obtain ⟨Q,_,hf⟩ := hH.divisor hd
    exact hno ⟨d,mem_Icc.mpr ⟨hf.pos,h₂.trans hP⟩,h₁,Q,hf⟩
  refine ⟨H,by rwa [hH.index],mem_Icc.mpr ⟨hH.full.finite_index,
    hH.index.trans_le (hc.le.trans hk')⟩,hg,⟨t,hr,f.relative hH hg eq⟩,?_⟩
  intro p hp he hm
  rw [f.index,eq] at hm
  rw [hH.index]
  exact (hp.dvd_mul.mp hm).resolve_right (hr p hp he)

end Bernoulli.Frame
