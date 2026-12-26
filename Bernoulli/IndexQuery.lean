module

public import Bernoulli.MaximalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the missing cyclic index by a single character query
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

theorem query_order (hb : ¬BitSingular B) (hv : v ∈ nullGroup q B) (z : I → ℤ) :
    addOrderOf (reduceVec q z ⬝ᵥ v) * cyclicIndex B z ≤ (intBits B).det.natAbs := by
  have : Finite ((I → ℤ) ⧸ imageGrid B) := finite_larger hb le_rfl
  have hh : imageGrid B ≤ plusOne B z := le_sup_left
  let f := (Submodule.factor hh).toAddMonoidHom
  have hs : Function.Surjective f := Submodule.factor_surjective hh
  let r := (imageGrid B).mkQ z
  have hz : f r = 0 := by
    change Submodule.factor hh ((imageGrid B).mkQ z) = 0
    rw [Submodule.factor_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (mem_grow.mpr ⟨0,(imageGrid B).zero_mem,1,by rw [one_smul,zero_add]⟩)
  have hd : ((addOrderOf r:ℤ) • z) ∈ imageGrid B := by
    apply (Quotient.mk_eq_zero _).mp
    change (imageGrid B).mkQ _ = 0
    rw [map_smul,natCast_zsmul]
    exact addOrderOf_nsmul_eq_zero r
  have he : addOrderOf (reduceVec q z ⬝ᵥ v) ∣ addOrderOf r := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]
    have h := annihilator hd hv
    have hc : reduceVec q ((addOrderOf r:ℤ) • z) = (addOrderOf r:ZMod q) • reduceVec q z := by
      ext i
      simp [reduceVec]
    rwa [hc,smul_dotProduct,smul_eq_mul] at h
  rw [det_index (int_det_ne hb)]
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (addOrderOf_pos _) he)).trans
    (cover_card hs r hz)

theorem query_witness (hb : ¬BitSingular B) (hq : (intBits B).det.natAbs ∣ q) :
    ∃ v ∈ nullGroup q B, ∀ z : I → ℤ, ∃ k, k ∣ addOrderOf v ∧
      reduceVec q z ⬝ᵥ ((addOrderOf v / k) • v) = 0 ∧
      logIndex B z ≤ W (nullGroup q B) 1 + log k := by
  let K := nullGroup q B
  obtain ⟨w,hw⟩ := AddMonoid.exists_addOrderOf_eq_exponent (has_exponent K)
  rw [← AddSubgroup.addOrderOf_coe] at hw
  refine ⟨w.val,w.property,fun z => ?_⟩
  let v := w.val
  let a := reduceVec q z ⬝ᵥ v
  have hd : addOrderOf a ∣ addOrderOf v := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (map_nsmul (query (reduceVec q z)) _ v).symm.trans
      (by rw [addOrderOf_nsmul_eq_zero,map_zero])
  obtain ⟨k,hk⟩ := hd
  have he := addOrderOf_pos v
  have hkp : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [hk,h,mul_zero] at he; omega)
  refine ⟨k,⟨_,hk.trans (Nat.mul_comm _ _)⟩,?_,?_⟩
  · change query (reduceVec q z) ((addOrderOf v / k) • v) = 0
    rw [hk,Nat.mul_div_cancel _ hkp,map_nsmul]
    exact addOrderOf_nsmul_eq_zero a
  have ht := Profile.lower K 1 he
  rw [score,show addOrderOf v = AddMonoid.exponent K from hw,full_num,Nat.cast_one,
    one_mul,← hw] at ht
  change log (Nat.card (nullGroup q B)) - log (addOrderOf v) ≤ _ at ht
  rw [null_det hb hq,hk,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (addOrderOf_pos _).ne')
    (Nat.cast_ne_zero.mpr hkp.ne')] at ht
  have hu := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (addOrderOf_pos a) (cyclic_pos hb z)))
    (Nat.cast_le.mpr (query_order hb w.property z))
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (addOrderOf_pos _).ne')
    (Nat.cast_ne_zero.mpr (cyclic_pos hb z).ne')] at hu
  unfold logIndex
  change _ ≤ W K 1 + _
  linarith only [ht,hu]

end Bernoulli.Frame
