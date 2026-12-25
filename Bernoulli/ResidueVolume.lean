module

public import Bernoulli.GridBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short representatives in the intrinsic binary quotient

Pass to a largest residue class, translate and divide by two. Using
the diameter instead of a radius makes the factor two exact.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module

variable {I T : Type} [Fintype I] {L : Grid I} {m : ℕ}

noncomputable def ballDigits (L : Grid I) (m : ℕ) : Set (Residue L) :=
  {y | ∃ v : L, reduce L v = y ∧ lengthSq v.val ≤ finrank ℤ L * (4:ℝ)^m}

theorem halve_fiber {v : T → L} (hi : Function.Injective v) {S : Set T}
    (a : S) (he : ∀ t ∈ S, ∀ u ∈ S, reduce L (v t) = reduce L (v u))
    (hv : ∀ t u, lengthSq (v t - v u).val ≤ finrank ℤ L * (4:ℝ)^(m+1)) :
    ∃ w : S → L, Function.Injective w ∧
      ∀ t u, lengthSq (w t - w u).val ≤ finrank ℤ L * (4:ℝ)^m := by
  have h (t : S) := half_exists (he t t.property a a.property)
  choose w hw using h
  have hd (t u : S) : (2:ℤ) • (w t - w u) = v t - v u := by
    rw [smul_sub,hw,hw,sub_sub_sub_cancel_right]
  refine ⟨w,?_,?_⟩
  · intro t u he'
    exact Subtype.ext (hi (sub_eq_zero.mp (by rw [← hd,he',sub_self,smul_zero])))
  intro t u
  have ht := hv t u
  rw [← hd,Submodule.coe_smul_of_tower,lengthSq_scale,Int.cast_ofNat,pow_succ (4:ℝ) m] at ht
  linarith only [ht]

variable [Finite T] [Nonempty T]

theorem diameter_log (k : ℕ) (hk : k ≤ m) (v : T → L) (hi : Function.Injective v)
    (hv : ∀ t u, lengthSq (v t - v u).val ≤ finrank ℤ L * (4:ℝ)^k) :
    totalLog T ≤ finrank ℤ L * Real.log 8 + k * sizeLog (ballDigits L m) := by
  classical
  induction k generalizing T with
  | zero =>
    simp only [pow_zero,mul_one] at hv
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact tiny_diameter v hi hv
  | succ k ih =>
    obtain ⟨a⟩ := (inferInstance : Nonempty T)
    let g := fun t => reduce L (v t - v a)
    obtain ⟨S,⟨s,hs⟩,he,hl⟩ := log_fiber g
    have hh : Set.range g ⊆ ballDigits L m := by
      rintro _ ⟨t,rfl⟩
      exact ⟨_,rfl,(hv t a).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk) (Nat.cast_nonneg _))⟩
    have he' (t : T) (ht : t ∈ S) (u : T) (hu : u ∈ S) : reduce L (v t) = reduce L (v u) := by
      have hh' := he t ht u hu
      unfold g at hh'
      rw [map_sub,map_sub] at hh'
      exact sub_left_inj.mp hh'
    obtain ⟨w,hw,hb⟩ := halve_fiber hi ⟨s,hs⟩ he' hv
    have : Nonempty S := ⟨⟨s,hs⟩⟩
    have h1 := ih (by omega) w hw hb
    have h2 := sizeLog_mono (Set.range_nonempty g) hh
    change sizeLog S ≤ _ at h1
    rw [Nat.cast_succ]
    linarith only [hl,h1,h2]

theorem digit_coverage (L : Grid I) (k : ℕ) :
    ((k:ℝ)+1) * (totalLog (Residue L) - sizeLog (ballDigits L (k+1))) ≤
      finrank ℤ L * (Real.log 8 + Real.log 2) + Real.log 2 + logSq L / 2 := by
  obtain ⟨T,hT,ht,v,hi,hv,hl⟩ := grid_cell L (R := 2^k) (by positivity)
  have h : (2*((2^k:ℕ):ℝ))^2 = (4:ℝ)^(k+1) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,mul_comm k,pow_mul,pow_succ' (4:ℝ) k]
    norm_num
  simp only [h] at hv
  have hd := diameter_log (k+1) le_rfl v hi hv
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hl
  rw [Nat.cast_succ] at hd
  rw [binary_total,residue_dim]
  linarith only [hl,hd]

end Bernoulli.Parity
