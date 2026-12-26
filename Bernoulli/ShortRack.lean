module

public import Bernoulli.FiberPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomially bounded generators inside a low-height plane
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}

def radius (n : ℕ) := 16*n^3

def rack (U : Parity.Grid (Fin n)) :=
  span ℤ {x | x ∈ U ∧ ∀ i, |x i| ≤ (radius n:ℤ)}

theorem rack_le (U : Parity.Grid (Fin n)) : rack U ≤ U :=
  span_le.mpr fun _ h => h.1

theorem rack_generated (U : Parity.Grid (Fin n)) : Generated (rack U) (radius n) := by
  apply span_le.mpr
  exact fun _ h => subset_span ⟨subset_span h,h.2⟩

theorem ball_mem (w : Scale n l u) {x : U}
    (h : lengthSq x.val ≤ finrank ℤ U * (4:ℝ)^(l+1)) : x.val ∈ rack U := by
  have he : (4:ℝ)^(l+1) ≤ (4*(n:ℝ))^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2,pow_mul,pow_succ (2:ℝ) l]
    have ht : (2:ℝ)^l ≤ 2*n := by exact_mod_cast w.window.lo
    apply pow_le_pow_left₀ (by positivity)
    linarith only [ht]
  have hu : lengthSq x.val ≤ radius n := by
    have hr := (grid_le U).trans_eq (Fintype.card_fin _)
    refine h.trans ((mul_le_mul (Nat.cast_le.mpr hr) he (by positivity) (by positivity)).trans_eq ?_)
    rw [radius]
    push_cast
    ring
  have ht := projected_weight x.val (Function.Embedding.refl _) hu
  refine subset_span ⟨x.property,fun i => ?_⟩
  have hh : (x.val i).natAbs ≤ radius n :=
    (single_le_sum (f := fun j => (x.val j).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans ht
  exact_mod_cast (Int.natCast_natAbs (x.val i)).symm.trans_le (Int.ofNat_le.mpr hh)

theorem rack_log (w : Scale n l u) (U : Parity.Grid (Fin n)) :
    sizeLog (ballDigits U (l+1)) ≤ finrank ℤ (rack U) * log 2 := by
  let S := ballDigits U (l+1)
  have hs : 0 ∈ S := by
    refine ⟨0,map_zero _,?_⟩
    change lengthSq (0 : Fin n → ℤ) ≤ _
    rw [lengthSq,realVec_zero,zero_dotProduct]
    positivity
  have : Nonempty S := ⟨⟨0,hs⟩⟩
  choose f hf he using fun a : S => (show ∃ x : U,
    reduce U x = a.val ∧ lengthSq x.val ≤ finrank ℤ U * (4:ℝ)^(l+1) from a.property)
  let g := fun a => (⟨(f a).val,ball_mem w (he a)⟩ : rack U)
  have hi : Function.Injective (fun a => reduce (rack U) (g a)) := by
    intro a b h
    obtain ⟨z,hz⟩ := half_exists h
    let p := inclusion (rack_le U)
    have hh : (2:ℤ) • p z = f a - f b := by rw [← map_smul,hz,map_sub]; rfl
    have ht := reduce_double (L := U) (p z)
    rw [← two_zsmul,hh,map_sub,hf,hf] at ht
    exact Subtype.ext (sub_eq_zero.mp ht)
  have hh : totalLog S ≤ totalLog (Residue (rack U)) := log_le_log
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hi))
  rw [binary_total (Residue (rack U)),residue_dim] at hh
  exact hh

end Bernoulli.Cube
