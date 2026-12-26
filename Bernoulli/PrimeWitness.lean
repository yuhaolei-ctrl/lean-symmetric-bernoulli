module

public import Bernoulli.ProfileIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive profile forces large nullity over a prime field
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod Real

variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]
variable {A : Sample I}

open Submodule Parity

variable [DecidableEq I]

variable {G : Type} [AddCommGroup G] [Finite G] {j : ℕ}

theorem num_mul (K : AddSubgroup G) (a b : ℕ) :
    num K (a*b) ≤ num K a * num K b := by
  have h : (times (cut K (a*b)) a).range ≤ cut K b := by
    rintro _ ⟨x,rfl⟩
    exact ⟨K.nsmul_mem x.property.1 _,by
      change b • (a • x.val) = 0
      rw [← mul_smul,mul_comm]
      exact x.property.2⟩
  have he := cut_card K (a*b) a
  rw [Nat.gcd_eq_right (dvd_mul_right _ _)] at he
  exact he.symm.le.trans (Nat.mul_le_mul_left _ (AddSubgroup.card_le_of_le h))

theorem prime_witness {K : AddSubgroup G} (h : 0 < W K j) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card K ∧ p ^ j < num K p := by
  let d := pivot K j
  have hd : Peak K j d := pivot_best _ _
  have hn : d ≠ 1 := by
    intro he
    have hu : num K 1 = 1 := by
      have heq : cut K 1 = ⊥ := by
        ext x
        simp only [mem_cut,one_smul,AddSubgroup.mem_bot]
        exact ⟨And.right,fun h => ⟨h ▸ K.zero_mem,h⟩⟩
      rw [num,heq]
      simp
    change 0 < score K j d at h
    simp [he,score,hu] at h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨z,hz⟩ := hd.realized
  refine ⟨p,hp,hpd.trans (hz ▸ addOrderOf_dvd_natCard z),?_⟩
  obtain ⟨a,ha⟩ := hpd
  have h0 := hd.pos
  rw [ha] at h0
  have hap := Nat.pos_of_mul_pos_left h0
  have hs := hd.first a hap (by
    rw [ha]
    exact (one_mul a).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hap))
  by_contra! hh
  have hu := (num_mul K p a).trans (Nat.mul_le_mul_right _ hh)
  have ht := Real.log_le_log (Nat.cast_pos.mpr (num_pos K (p*a))) (Nat.cast_le.mpr hu)
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ hp')
    (Nat.cast_ne_zero.mpr (num_pos K a).ne'),Real.log_pow] at ht
  rw [score,score,ha,Nat.cast_mul,Real.log_mul hp' (Nat.cast_ne_zero.mpr hap.ne')] at hs
  linarith

omit [DecidableEq I] in
theorem prime_null (p : ℕ) [Fact p.Prime] (A : Sample I) :
    Nat.card (nullGroup p A) = p ^ defect (binary (ZMod p) A) := by
  let V := (binary (ZMod p) A).mulVecLin.ker
  change Nat.card V = _
  rw [Nat.card_congr (Module.finBasis (ZMod p) V).equivFun.toEquiv,Nat.card_fun,
    Nat.card_eq_fintype_card (α := ZMod p),ZMod.card,Nat.card_fin]
  rfl

theorem defect_witness (hA : ¬ BitSingular A) (h : 0 < W (nullGroup q A) j) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p ≤ (intBits A).det.natAbs ∧
      j < defect (binary (ZMod p) A) := by
  obtain ⟨p,hp,hpd,hm⟩ := prime_witness h
  have hp' : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp',(Nat.le_of_dvd Nat.card_pos hpd).trans (null_le_det q hA),?_⟩
  have hh := hm.trans_le (torsion_embed q p hA)
  rw [prime_null] at hh
  exact (pow_lt_pow_iff_right₀ hp.one_lt).mp hh

end Bernoulli.Profile
