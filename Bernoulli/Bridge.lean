module

public import Bernoulli.ProfileStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The connecting homomorphism from a modular kernel to the integer cokernel
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod Real

variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]
variable {A : Sample I}

open Submodule Parity

def reduceVec (q : ℕ) (v : I → ℤ) : I → ZMod q := fun i => v i

omit [Fintype I] [NeZero q] in
theorem reduce_sub (u v : I → ℤ) : reduceVec q (u-v) = reduceVec q u - reduceVec q v :=
  funext fun _ => Int.cast_sub _ _

omit [Fintype I] [NeZero q] in
theorem reduce_zero (v : I → ℤ) :
    reduceVec q v = 0 ↔ ∃ z : I → ℤ, v = (q:ℤ) • z := by
  constructor
  · intro h
    choose z hz using fun i => (intCast_zmod_eq_zero_iff_dvd (v i) q).mp (congrFun h i)
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩
    exact funext fun i => (intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z i,rfl⟩

theorem reduce_matrix (A : Sample I) (z : I → ℤ) :
    reduceVec q (intBits A *ᵥ z) = binary (ZMod q) A *ᵥ reduceVec q z := by
  classical
  rw [← cast_binary]
  exact funext (RingHom.map_mulVec (Int.castRingHom (ZMod q)) _ z)

omit [Fintype I] in
theorem reduce_surj (v : I → ZMod q) : ∃ z, reduceVec q z = v :=
  ⟨fun i => ((v i).val : ℤ),funext fun i => by
    change (((v i).val : ℤ) : ZMod q) = v i
    rw [Int.cast_natCast,natCast_zmod_val]⟩

def Links (A : Sample I) (v : I → ZMod q) (y : I → ℤ) :=
  ∃ z, reduceVec q z = v ∧ intBits A *ᵥ z = (q:ℤ) • y

theorem linked (v : nullGroup q A) : ∃ y, Links A v.val y := by
  obtain ⟨z,hz⟩ := reduce_surj v.val
  have h : reduceVec q (intBits A *ᵥ z) = 0 := by
    rw [reduce_matrix,hz]
    exact v.property
  obtain ⟨y,hy⟩ := (reduce_zero _).mp h
  exact ⟨y,z,hz,hy⟩

omit [NeZero q] in
theorem Links.sub {u v : I → ZMod q} {x y : I → ℤ}
    (h : Links A u x) (g : Links A v y) : Links A (u - v) (x-y) := by
  obtain ⟨s,rfl,hs⟩ := h
  obtain ⟨t,rfl,ht⟩ := g
  exact ⟨s-t,reduce_sub _ _,by rw [mulVec_sub,hs,ht,smul_sub]⟩

variable [DecidableEq I]

theorem Links.zero {v : I → ZMod q} {y : I → ℤ} (h : Links A v y)
    (hv : v = 0) : y ∈ imageGrid A := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,rfl⟩ := (reduce_zero _).mp (hs.trans hv)
  rw [mulVec_smul] at he
  exact ⟨t,funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne q)) (congrFun he i)⟩

theorem Links.unique {v : I → ZMod q} {x y : I → ℤ}
    (h : Links A v x) (g : Links A v y) : (imageGrid A).mkQ x = (imageGrid A).mkQ y := by
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((h.sub g).zero (sub_self _))

noncomputable def bridge (q : ℕ) [NeZero q] (A : Sample I) :
    nullGroup q A →+ ((I → ℤ) ⧸ imageGrid A) :=
  AddMonoidHom.mk' (fun x => (imageGrid A).mkQ (linked x).choose) (by
    intro x y
    rw [← map_add]
    apply (linked _).choose_spec.unique
    obtain ⟨s,hs,he⟩ := (linked x).choose_spec
    obtain ⟨t,ht,hf⟩ := (linked y).choose_spec
    exact ⟨s+t,by
      change _ = x.val + y.val
      rw [← hs,← ht]
      exact funext fun _ => Int.cast_add _ _,
      by rw [mulVec_add,he,hf,smul_add]⟩)

end Bernoulli.Profile
