module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting bounded torsion without choosing invariant factors
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {K U : AddSubgroup G} {d e j : ℕ}

def cut (K : AddSubgroup G) (d : ℕ) : AddSubgroup G where
  carrier := {x | x ∈ K ∧ d • x = 0}
  zero_mem' := ⟨K.zero_mem,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
    exact ⟨K.add_mem hx hy,by rw [smul_add,he,hf,add_zero]⟩
  neg_mem' := by
    rintro x ⟨hx,he⟩
    exact ⟨K.neg_mem hx,by rw [smul_neg,he,neg_zero]⟩

noncomputable def num (K : AddSubgroup G) (d : ℕ) := Nat.card (cut K d)

@[simp] theorem mem_cut {x : G} : x ∈ cut K d ↔ x ∈ K ∧ d • x = 0 := Iff.rfl

theorem cut_le (K : AddSubgroup G) (d : ℕ) : cut K d ≤ K := fun _ h => h.1

theorem cut_mono (K : AddSubgroup G) (hd : d ∣ e) : cut K d ≤ cut K e := by
  intro x h
  exact ⟨h.1,addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr h.2).trans hd)⟩

theorem cut_cut (K : AddSubgroup G) (d e : ℕ) : cut (cut K d) e = cut K (d.gcd e) := by
  ext x
  simp only [mem_cut,← addOrderOf_dvd_iff_nsmul_eq_zero,Nat.dvd_gcd_iff,and_assoc]

def times (K : AddSubgroup G) (e : ℕ) : K →+ G where
  toFun x := e • x.val
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

theorem times_card (K : AddSubgroup G) (e : ℕ) :
    num K e * Nat.card (times K e).range = Nat.card K := by
  let f : (times K e).ker ≃ cut K e := {
    toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [num,← Nat.card_congr f]
  exact AddSubgroup.card_ker_mul_card_range _

theorem times_le (h : K ≤ U) (e : ℕ) : (times K e).range ≤ (times U e).range := by
  rintro x ⟨v,rfl⟩
  exact ⟨⟨v.val,h v.property⟩,rfl⟩

theorem cut_card (K : AddSubgroup G) (d e : ℕ) :
    num K (d.gcd e) * Nat.card (times (cut K d) e).range = num K d := by
  simpa only [num,cut_cut] using times_card (cut K d) e

variable [Finite G]

theorem num_pos (K : AddSubgroup G) (d : ℕ) : 0 < num K d := Nat.card_pos

theorem num_le (K : AddSubgroup G) (d : ℕ) : num K d ≤ Nat.card K :=
  AddSubgroup.card_le_of_le (cut_le _ _)

theorem num_lcm (K : AddSubgroup G) (d e : ℕ) :
    num K d * num K e ≤ num K (d.lcm e) * num K (d.gcd e) := by
  have h := AddSubgroup.card_le_of_le (times_le (cut_mono K (Nat.dvd_lcm_left d e)) e)
  have hl := cut_card K (d.lcm e) e
  rw [Nat.gcd_eq_right (Nat.dvd_lcm_right d e)] at hl
  calc
    _ = num K (d.gcd e) * Nat.card (times (cut K d) e).range * num K e :=
      by rw [cut_card]
    _ ≤ num K (d.gcd e) * Nat.card (times (cut K (d.lcm e)) e).range * num K e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = _ := by rw [mul_comm _ (num K e),mul_left_comm,hl,mul_comm]

theorem num_compare (h : K ≤ U) (hd : e ∣ d) :
    num K d * num U e ≤ num U d * num K e := by
  have hm := AddSubgroup.card_le_of_le (times_le (show cut K d ≤ cut U d from
    fun _ hx => ⟨h hx.1,hx.2⟩) e)
  have hk := cut_card K d e
  have hu := cut_card U d e
  rw [Nat.gcd_eq_right hd] at hk hu
  rw [← hk,← hu,mul_right_comm _ _ (num U e),mul_right_comm (num U e),mul_comm (num U e)]
  exact Nat.mul_le_mul_left _ hm

end Bernoulli.Profile
