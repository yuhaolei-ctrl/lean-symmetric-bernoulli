module

public import Bernoulli.CyclicHead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pairing on the kernel at the optimal cutoff
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {K U : AddSubgroup G} {d e j : ℕ}
variable [Finite G]
variable {C : Type} [AddCommGroup C] [IsAddCyclic C] [Finite C]
    [Finite H] {M : AddSubgroup H}

omit [Finite G] [Finite C] [IsAddCyclic C] in
theorem map_card (K : AddSubgroup G) (f : G →+ C) (d : ℕ) :
    num K d = num (K ⊓ f.ker) d * heads K f d := by
  let e : (firstMap K f d).ker ≃ cut (K ⊓ f.ker) d := {
    toFun := fun x => ⟨x.val.val,⟨x.val.property.1,x.property⟩,x.val.property.2⟩
    invFun := fun x => ⟨⟨x.val,x.property.1.1,x.property.2⟩,x.property.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [num,num,heads,← Nat.card_congr e]
  exact (AddSubgroup.card_ker_mul_card_range _).symm

omit [Finite G] [IsAddCyclic C] in
theorem order_cost {x : G} (f : G →+ C) (hx : x ∈ cut K d) :
    num (K ⊓ f.ker) d * addOrderOf (f x) ≤ num K d := by
  have h : f x ∈ (firstMap K f d).range := ⟨⟨x,hx⟩,rfl⟩
  have ht : addOrderOf (f x) ≤ heads K f d := by
    have hu := addOrderOf_dvd_natCard (⟨f x,h⟩ : (firstMap K f d).range)
    rw [← AddSubgroup.addOrderOf_coe] at hu
    exact Nat.le_of_dvd Nat.card_pos hu
  exact (Nat.mul_le_mul_left _ ht).trans_eq (map_card _ _ _).symm

theorem order_slice (x : G) (hd : d ∣ addOrderOf x) :
    addOrderOf ((addOrderOf x / d) • x) = d := by
  have hx := addOrderOf_pos x
  have hp := Nat.pos_of_dvd_of_pos hd hx
  obtain ⟨b,hb⟩ := hd
  rw [addOrderOf_nsmul,hb,Nat.mul_div_cancel_left _ hp,Nat.gcd_eq_right (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (hb ▸ hx : 0 < d*b))]

omit [Finite C] [IsAddCyclic C] in
theorem factor_dot (f : G →+ C) (x : G) (hd : d ∣ e) (hk : e ∣ addOrderOf x) :
    (e/d) • f ((addOrderOf x / e) • x) = f ((addOrderOf x / d) • x) := by
  have hp := Nat.pos_of_dvd_of_pos (hd.trans hk) (addOrderOf_pos x)
  have hh : addOrderOf x / e * (e / d) = addOrderOf x / d := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_assoc,Nat.div_mul_cancel hd,Nat.div_mul_cancel hk,Nat.div_mul_cancel (hd.trans hk)]
  rw [← map_nsmul,← mul_smul,mul_comm (e/d),hh]

def Paired (K : AddSubgroup G) (M : AddSubgroup H) (f : G →+ C) (l : H →+ C) :=
  ∀ d : ℕ, 0 < d → ∀ x ∈ cut K d, addOrderOf x = d →
    ∀ z ∈ cut M d, (d / addOrderOf (f x)) • l z = 0

theorem step {f : G →+ C} {l : H →+ C}
    (h : CyclicStep K M (K ⊓ f.ker) l) (hp : Paired K M f l)
    {x : G} (hx : x ∈ K) (he : addOrderOf x = pivot K j) :
    ∃ k : ℕ, k ∣ pivot K j ∧ f ((addOrderOf x / k) • x) = 0 ∧
      W M (j+1) ≤ W K (j+2) + 2 * Real.log k := by
  let d := pivot M (j+1)
  have hd : 0 < d := (pivot_best _ _).pos
  have hb : d ∣ addOrderOf x := he.symm ▸ h.interlaces.dvd j
  let y := (addOrderOf x / d) • x
  have hy : addOrderOf y = d := order_slice x hb
  have hz : y ∈ cut K d := ⟨K.nsmul_mem hx _,addOrderOf_dvd_iff_nsmul_eq_zero.mp hy.dvd⟩
  let o := addOrderOf (f y)
  have ho : o ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul,hz.2,map_zero])
  let k := d / o
  have hk : k ∣ d := Nat.div_dvd_of_dvd ho
  have hk' : 0 < k := Nat.div_pos (Nat.le_of_dvd hd ho) (addOrderOf_pos _)
  have he' : d = k * o := (Nat.div_mul_cancel ho).symm
  refine ⟨k,(hk.trans hb).trans he.dvd,?_,step_cost K M j hk' ?_⟩
  · rw [← factor_dot f x hk hb,show d/k = o by rw [he',Nat.mul_div_cancel_left _ hk']]
    exact addOrderOf_nsmul_eq_zero _
  exact h.count hk' he' (order_cost f hz) (hp d hd y hz hy)

end Bernoulli.Profile
