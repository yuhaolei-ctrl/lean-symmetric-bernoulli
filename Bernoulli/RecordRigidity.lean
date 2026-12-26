module

public import Bernoulli.SheetForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of a maximal extension from a bounded-prime record
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

theorem integral_coprime {a b : ℕ} (hc : a.Coprime b) {x : ℝ}
    (ha : Whole ((a:ℝ)*x)) (hb : Whole ((b:ℝ)*x)) : Whole x := by
  obtain ⟨s,t,h⟩ := hc.isCoprime
  have hh : (s:ℝ)*a+(t:ℝ)*b = 1 := by exact_mod_cast h
  have he := (ha.scale s).add (hb.scale t)
  rwa [← mul_assoc,← mul_assoc,← add_mul,hh,one_mul] at he

/-- The fractional part of a pairing of two individually admissible vectors
has a common denominator whose prime factors are bounded by P. -/
def Controlled (P : ℕ) (A : Mat I) :=
  ∃ g, 0 < g ∧ Smooth P g ∧ ∀ L U, Complete A L → Complete A U →
    ∀ x ∈ L, ∀ y ∈ U, Whole ((g:ℝ)*form A x y)

def Records (P : ℕ) (L : Set (I → ℝ)) (H : Parity.Grid I) :=
  ∃ G, L = sheet G ∧ Record P G H

omit [DecidableEq I] in
theorem Records.spread (h : Records P L H) :
    sheet H ⊆ L ∧ ∃ t : ℕ, Rough P t ∧ ∀ x ∈ L, (t:ℝ) • x ∈ sheet H := by
  obtain ⟨G,rfl,hg⟩ := h
  exact ⟨sheet_anti hg.incl,hg.multiply⟩

omit [DecidableEq I] in
theorem Controlled.rigid (hc : Controlled P A) (hl : Complete A L) (hu : Complete A U)
    (hL : Records P L H) (hU : Records P U H) : L ⊆ U := by
  obtain ⟨g,_,hg,he⟩ := hc
  obtain ⟨_,t,ht,hs⟩ := hL.spread
  have hgt : g.Coprime t := Nat.coprime_of_dvd (fun p hp hd => ht p hp (hg p hp hd))
  apply hl.extends hu
  intro x hx y hy
  apply integral_coprime hgt (he _ _ hl hu _ hx _ hy)
  rw [← form_scale]
  exact hu.integral _ (hU.spread.1 (hs _ hx)) _ hy

omit [DecidableEq I] in
theorem Controlled.separate (hc : Controlled P A) (hl : Complete A L) (hu : Complete A U)
    (hL : Records P L H) (hU : Records P U H) : L = U :=
  Set.Subset.antisymm (hc.rigid hl hu hL hU) (hc.rigid hu hl hU hL)

theorem Complete.records (f : Complete A L) (hs : Aᵀ = A) (ha : A.det ≠ 0)
    (hk : 1 < K) (hP : K*P ≤ M) (hk' : K ≤ M) (hno : ¬LargeIndex K M A) :
    ∃ H, Fits A (Index H) H ∧ Index H ∈ Icc 1 M ∧ Records P L H := by
  obtain ⟨G,hg,hL⟩ := f.fits hs ha
  obtain ⟨H,he,hi,hr⟩ := hg.record hk hP hk' hno
  exact ⟨_,he,hi,G,hL,hr⟩

end Bernoulli.Frame
