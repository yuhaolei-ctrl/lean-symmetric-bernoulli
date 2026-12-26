module

public import Bernoulli.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injectivity and surjectivity of the connecting map
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod Real

variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]
variable {A : Sample I}

open Submodule Parity

variable [DecidableEq I]

theorem bridge_apply (x : nullGroup q A) {y : I → ℤ} (h : Links A x.val y) :
    bridge q A x = (imageGrid A).mkQ y := (linked x).choose_spec.unique h

theorem bridge_injective (hA : ¬ BitSingular A) : Function.Injective (bridge q A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := linked x
  rw [bridge_apply x hy] at hx
  obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨w,hw,he⟩ := hy
  change intBits A *ᵥ z = y at hz
  rw [← hz,← mulVec_smul] at he
  exact Subtype.ext (hw.symm.trans ((reduce_zero w).mpr
    ⟨z,int_injective (int_det_ne hA) he⟩))

theorem null_le_det (q : ℕ) [NeZero q] (hA : ¬ BitSingular A) :
    Nat.card (nullGroup q A) ≤ (intBits A).det.natAbs := by
  have : Finite ((I → ℤ) ⧸ imageGrid A) := finite_larger hA (le_refl _)
  rw [det_index (int_det_ne hA)]
  change _ ≤ Nat.card ((I → ℤ) ⧸ imageGrid A)
  exact Nat.card_le_card_of_injective (bridge q A) (bridge_injective hA)

theorem bridge_hits {y : (I → ℤ) ⧸ imageGrid A} (hy : q • y = 0) :
    ∃ z, bridge q A z = y := by
  obtain ⟨x,rfl⟩ := (imageGrid A).mkQ_surjective y
  have hk : (q:ℤ) • x ∈ imageGrid A := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (imageGrid A).mkQ _ = 0
    rw [_root_.map_smul,natCast_zsmul]
    exact hy
  obtain ⟨z,hz⟩ := hk
  change intBits A *ᵥ z = (q:ℤ) • x at hz
  have hm : reduceVec q z ∈ nullGroup q A := by
    rw [mem_nullGroup,← reduce_matrix,reduce_zero]
    exact ⟨x,hz⟩
  exact ⟨⟨_,hm⟩,bridge_apply _ ⟨z,rfl,hz⟩⟩

theorem bridge_surjective (hA : ¬ BitSingular A) (hq : (intBits A).det.natAbs ∣ q) :
    Function.Surjective (bridge q A) := by
  intro y
  apply bridge_hits
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [det_index (int_det_ne hA)] at hq
  exact (addOrderOf_dvd_natCard _).trans hq

theorem null_det (hA : ¬ BitSingular A) (hq : (intBits A).det.natAbs ∣ q) :
    Nat.card (nullGroup q A) = (intBits A).det.natAbs := by
  rw [det_index (int_det_ne hA)]
  exact Nat.card_congr (Equiv.ofBijective (bridge q A)
    ⟨bridge_injective hA,bridge_surjective hA hq⟩)

theorem cover_card {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
    {f : G →+ H} (hf : Function.Surjective f) (z : G) (hz : f z = 0) :
    addOrderOf z * Nat.card H ≤ Nat.card G := by
  have hu : z ∈ f.ker := hz
  have h := addOrderOf_dvd_natCard (⟨z,hu⟩ : f.ker)
  rw [← AddSubgroup.addOrderOf_coe] at h
  have he : Nat.card f.range = Nat.card H := Nat.card_congr
    (Equiv.ofBijective (fun x : f.range => x.val) ⟨Subtype.val_injective,by
      intro x
      exact ⟨⟨x,hf x⟩,rfl⟩⟩)
  rw [← AddSubgroup.card_ker_mul_card_range f,he]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos h)

end Bernoulli.Profile
