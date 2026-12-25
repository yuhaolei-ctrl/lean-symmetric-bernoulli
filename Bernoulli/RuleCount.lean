module

public import Bernoulli.RuleDivision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Counting columns specified by short integral rules
-/

@[expose] public section

namespace Bernoulli.Parity

open Module

variable {I T J : Type} [Fintype I] {U : Grid I} {b k K H m : ℕ}

omit [Fintype I] in
theorem output_distinguished {x : T → U} {d : ℕ} (hd : 0 < d) (hb : d ≤ b)
    (hm : 2*b*H < 2^m) {f : J → U →ₗ[ℤ] ℤ} {z : J → T → ℤ}
    (hi : Function.Injective z) (hh : ∀ j t, |z j t| ≤ (H:ℤ))
    (he : ∀ j t, f j (x t) = (d:ℤ) * z j t) : Distinguished f m := by
  intro i j hv
  apply hi
  funext t
  have h := hv (x t)
  rw [he,he,← mul_sub] at h
  have hu : |(d:ℤ) * (z i t - z j t)| < (2:ℤ)^m := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]
    have ht : |z i t - z j t| ≤ (2:ℤ)*H := by
      have := abs_le.mp (hh i t)
      have := abs_le.mp (hh j t)
      rw [abs_le]
      omega
    refine lt_of_le_of_lt (mul_le_mul ((Nat.cast_le (α := ℤ)).mpr hb) ht (abs_nonneg _) (by positivity)) ?_
    rw [← mul_assoc,mul_comm (b:ℤ)]
    exact_mod_cast hm
  have hx := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
    rw [← Nat.cast_lt (α := ℤ),Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_pos (show (0:ℤ) < 2^m by positivity)]
    exact hu)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by positivity))

theorem short_outputs [Finite J] [Nonempty J] (x : T → U)
    (hm : 2*b*H < 2^m) (hk : b * finrank ℤ U * 4^k ≤ K^2)
    {z : J → T → ℤ} (hi : Function.Injective z) (hh : ∀ j t, |z j t| ≤ (H:ℤ))
    (hg : ∀ j, ∃ (d : ℕ) (f : U →ₗ[ℤ] ℤ), 0 < d ∧ d ≤ b ∧ ShortRule b f ∧
      ∀ t, f (x t) = (d:ℤ) * z j t) :
    totalLog J ≤ Real.log ((b:ℝ)+1) + m * ruleCost U k K := by
  classical
  choose d f hd hb hf he using hg
  obtain ⟨S,⟨a,ha⟩,hc,hl⟩ := log_fiber d
  have : Nonempty S := ⟨⟨a,ha⟩⟩
  let := Fintype.ofFinite S
  have hu : sizeLog (Set.range d) ≤ Real.log ((b:ℝ)+1) := by
    have hs : Set.range d ⊆ ↑(Finset.Iic b) := by rintro _ ⟨j,rfl⟩; exact Finset.mem_Iic.mpr (hb j)
    have ht : 0 < (Set.range d).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
    have hh' := Set.ncard_le_ncard hs
    apply Real.log_le_log (by positivity)
    rw [Set.ncard_coe_finset,Nat.card_Iic] at hh'
    exact_mod_cast hh'
  have hdi : Distinguished (fun i : S => f i.val) m := by
    refine output_distinguished (x := x) (hd a) (hb a) hm
      (hi.comp (Subtype.val_injective (p := (· ∈ S)))) (fun j => hh j.val) ?_
    intro j t
    rw [he,hc j j.property a ha]; rfl
  have hs := rule_division m (fun i : S => hf i.val) hk hdi
  change sizeLog S ≤ _ at hs
  linarith only [hs,hl,hu]

end Bernoulli.Parity
