module

public import Bernoulli.PrimeTail
public import Bernoulli.ProductCost
import Mathlib.Tactic.FieldSimp

/-!
# Detecting the generated subgroup by the prime projections
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix ZMod

variable {p q : ℕ}

section
variable [NeZero p] [NeZero q]

theorem right_zero_iff (x : ZMod (p*q)) : rightMod p q x = 0 ↔ q ∣ x.val := by
  conv => lhs; rw [← natCast_zmod_val x,map_natCast]
  exact ZMod.natCast_eq_zero_iff _ _

theorem right_zero_lift {x : ZMod (p*q)} (h : rightMod p q x = 0) :
    ∃ y : ZMod (p*q), (q:ZMod (p*q)) * y = x := by
  obtain ⟨z,hz⟩ := (right_zero_iff x).mp h
  exact ⟨z,by rw [← Nat.cast_mul,← hz,natCast_zmod_val]⟩

theorem mul_zero_iff_left (x : ZMod (p*q)) :
    (q:ZMod (p*q)) * x = 0 ↔ leftMod p q x = 0 := by
  nth_rw 1 [← natCast_zmod_val x]
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [Nat.mul_comm p q]
  rw [Nat.mul_dvd_mul_iff_left (NeZero.pos q),left_zero_iff]

theorem character_layer_left (x : ZMod (p*q)) :
    stdAddChar ((q:ZMod (p*q)) * x) = stdAddChar (leftMod p q x) := by
  rw [← natCast_zmod_val x,map_natCast,← Nat.cast_mul]
  rw [← Int.cast_natCast,← Int.cast_natCast (R := ZMod p),stdAddChar_coe,stdAddChar_coe]
  congr 1
  push_cast
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

end

variable [Fact p.Prime] [Fact q.Prime]

theorem product_unit {x : ZMod (p*q)} (hp : leftMod p q x ≠ 0) (hq : rightMod p q x ≠ 0) :
    IsUnit x := by
  have hl := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (mt (left_zero_iff x).mpr hp)
  have hr := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr (mt (right_zero_iff x).mpr hq)
  have hu := (ZMod.isUnit_iff_coprime x.val (p*q)).mpr
    (Nat.coprime_mul_iff_right.mpr ⟨hl.symm,hr.symm⟩)
  rwa [natCast_zmod_val] at hu

theorem product_fills {S : Finset (ZMod (p*q))} {x y : ZMod (p*q)}
    (hx : x ∈ S) (hy : y ∈ S) (hp : leftMod p q x ≠ 0) (hq : rightMod p q y ≠ 0) :
    Fills S := by
  by_cases he : rightMod p q x = 0
  · by_cases hf : leftMod p q y = 0
    · have h1 : leftMod p q (x-y) ≠ 0 := by rwa [map_sub,hf,sub_zero]
      have h2 : rightMod p q (x-y) ≠ 0 := by rwa [map_sub,he,zero_sub,neg_ne_zero]
      intro D hd hc
      exact fills_unit (hc _ (hd hx) _ (hd hy)) (product_unit h1 h2) D (Subset.refl _) hc
    exact fills_unit hy (product_unit hf hq)
  exact fills_unit hx (product_unit hp he)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem product_wide {v : ι → ZMod (p*q)} {l : ℕ}
    (hp : l < #(active (leftMod p q ∘ v))) (hq : l < #(active (rightMod p q ∘ v))) :
    Wide l v := by
  intro S hs
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt hp)
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt hq)
  rw [mem_active] at hi hj
  exact product_fills (mem_image_of_mem _ (mem_compl.mpr hi')) (mem_image_of_mem _ (mem_compl.mpr hj'))
    hi hj

omit [DecidableEq ι] in
theorem peaked_right {r : ZMod (p*q)} {v : ι → ZMod (p*q)}
    (hr : r ≠ 0) (he : leftMod p q r = 0) (h : Peaked (r • v)) :
    Resonant (rightMod p q ∘ v) := by
  obtain ⟨a,rfl⟩ := left_zero_lift he
  have hn : rightMod p q a ≠ 0 := mt (mul_zero_iff_right a).mpr hr
  refine ⟨_,hn,?_⟩
  simpa only [Peaked,Pi.smul_apply,smul_eq_mul,mul_assoc,fast,multiplier,
    character_layer,map_mul,Function.comp_apply] using h

omit [DecidableEq ι] in
theorem peaked_left {r : ZMod (p*q)} {v : ι → ZMod (p*q)}
    (hr : r ≠ 0) (he : rightMod p q r = 0) (h : Peaked (r • v)) :
    Resonant (leftMod p q ∘ v) := by
  obtain ⟨a,rfl⟩ := right_zero_lift he
  have hn : leftMod p q a ≠ 0 := mt (mul_zero_iff_left a).mpr hr
  refine ⟨_,hn,?_⟩
  simpa only [Peaked,Pi.smul_apply,smul_eq_mul,mul_assoc,fast,multiplier,
    character_layer_left,map_mul,Function.comp_apply] using h

end Bernoulli
