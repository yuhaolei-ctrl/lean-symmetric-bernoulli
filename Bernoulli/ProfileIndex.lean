module

public import Bernoulli.BridgeIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the best cyclic index by the first kernel profile
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod Real

variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]
variable {A : Sample I}

open Submodule Parity

variable [DecidableEq I]

theorem torsion_embed (q p : ℕ) [NeZero q] [NeZero p] (hA : ¬ BitSingular A) :
    num (nullGroup q A) p ≤ Nat.card (nullGroup p A) := by
  have h (x : cut (nullGroup q A) p) :
      ∃ y, bridge p A y = bridge q A ⟨x.val,x.property.1⟩ := by
    apply bridge_hits
    rw [← map_nsmul]
    exact (congrArg (bridge q A) (Subtype.ext x.property.2)).trans (map_zero _)
  choose f hf using h
  apply Nat.card_le_card_of_injective f
  intro x y he
  have hxy := (hf x).symm.trans ((congrArg (bridge p A) he).trans (hf y))
  exact Subtype.ext (congrArg (fun t : nullGroup q A => t.val) (bridge_injective hA hxy))

theorem full_num {G : Type} [AddCommGroup G] (K : AddSubgroup G) :
    num K (AddMonoid.exponent K) = Nat.card K := by
  have he : cut K (AddMonoid.exponent K) = K := by
    apply le_antisymm (cut_le _ _)
    intro x hx
    exact ⟨hx,congrArg Subtype.val (AddMonoid.exponent_nsmul_eq_zero (⟨x,hx⟩ : K))⟩
  rw [num,he]

theorem cyclic_cost (hA : ¬ BitSingular A) (hq : (intBits A).det.natAbs ∣ q)
    (z : nullGroup q A) : ∃ v, addOrderOf z * cyclicIndex A v ≤ Nat.card (nullGroup q A) := by
  obtain ⟨v,hv⟩ := (imageGrid A).mkQ_surjective (bridge q A z)
  have hl : imageGrid A ≤ plusOne A v := le_sup_left
  let f := (Submodule.factor hl).toAddMonoidHom.comp (bridge q A)
  have hf : Function.Surjective f :=
    (Submodule.factor_surjective hl).comp (bridge_surjective hA hq)
  refine ⟨v,cover_card hf z ?_⟩
  change Submodule.factor hl (bridge q A z) = 0
  rw [← hv,Submodule.factor_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact mem_grow.mpr ⟨0,(imageGrid A).zero_mem,1,by rw [one_smul,zero_add]⟩

theorem cyclic_price (hA : ¬ BitSingular A) (hq : (intBits A).det.natAbs ∣ q) :
    ∃ v, logIndex A v ≤ W (nullGroup q A) 1 := by
  let K := nullGroup q A
  obtain ⟨z,hz⟩ := AddMonoid.exists_addOrderOf_eq_exponent (has_exponent K)
  obtain ⟨v,hv⟩ := cyclic_cost hA hq z
  have he := addOrderOf_pos z
  rw [hz] at he hv
  have hp := cyclic_pos hA v
  refine ⟨v,le_trans ?_ (lower K 1 he)⟩
  rw [score,full_num,Nat.cast_one,one_mul,le_sub_iff_add_le',logIndex,
    ← Real.log_mul (Nat.cast_ne_zero.mpr he.ne') (Nat.cast_ne_zero.mpr hp.ne'),
    ← Nat.cast_mul]
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos he hp)) (Nat.cast_le.mpr hv)

end Bernoulli.Profile
