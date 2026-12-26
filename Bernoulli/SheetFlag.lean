module

public import Bernoulli.RecordRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fractional vector of prime denominator forces a marked index
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

def Standard (x : I → ℝ) := ∃ z, x = realVec z

def Flag (p : ℕ) (L : Set (I → ℝ)) :=
  ∃ x ∈ L, ¬ Standard x ∧ Standard ((p:ℝ) • x)

omit [DecidableEq I] [Fintype I] in
theorem standard_iff : Standard x ↔ ∀ i, Whole (x i) := by
  constructor
  · rintro ⟨v,rfl⟩ i
    exact Whole.intCast _
  intro h
  choose z hz using h
  exact ⟨z,(funext hz).symm⟩

omit [DecidableEq I] [Fintype I] in
theorem standard_coprime (hp : p.Coprime h)
    (hu : Standard ((p:ℝ) • x)) (hv : Standard ((h:ℝ) • x)) : Standard x := by
  rw [standard_iff] at *
  exact fun i => integral_coprime hp (hu i) (hv i)

theorem sheet_clear (hg : 0 < Index G) (hx : x ∈ sheet G) :
    Standard ((Index G:ℝ) • x) := by
  apply standard_iff.mpr
  intro i
  have he := hx _ (annihilate hg (Pi.single i 1))
  have hu : realVec (Pi.single i (1:ℤ)) = Pi.single i (1:ℝ) := by
    funext j
    simp [realVec,Pi.single_apply]
  rw [realVec_smul,hu,smul_dotProduct,single_one_dotProduct,Int.cast_natCast] at he
  exact he

theorem Flag.divides (hp : p.Prime) (f : Flag p (sheet G)) :
    p ∣ Index G := by
  by_contra hd
  obtain ⟨x,hx,hn,he⟩ := f
  have hg : 0 < Index G := Nat.pos_of_ne_zero (fun hz => hd (by rw [hz]; exact dvd_zero _))
  exact hn (standard_coprime (hp.coprime_iff_not_dvd.mpr hd) he (sheet_clear hg hx))

theorem Flag.record (hp : p.Prime) (hle : p ≤ P)
    (f : Flag p L) (r : Records P L H) : p ∣ Index H := by
  obtain ⟨G,rfl,hr⟩ := r
  exact hr.mark p hp hle (f.divides hp)

omit [DecidableEq I] [Fintype I] in
theorem flag_of_relation {v : I → ℤ} (hv : ¬ ∀ i, (p:ℤ) ∣ v i)
    (hx : x ∈ L) (he : (p:ℝ) • x = realVec v) : Flag p L := by
  refine ⟨x,hx,?_,v,he⟩
  rintro ⟨z,rfl⟩
  apply hv
  intro i
  refine ⟨z i,?_⟩
  have hu := congrFun he i
  rw [Pi.smul_apply,smul_eq_mul,realVec,realVec] at hu
  exact_mod_cast hu.symm

end Bernoulli.Frame
