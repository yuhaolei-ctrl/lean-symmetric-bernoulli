module

public import Bernoulli.DiagonalPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact upper price for one integral lattice extension
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

namespace Chart

variable {A : Mat I} {C : Chart A h} {a x : I → ℤ} {d : ℤ}

variable [NeZero h] [NeZero t]

theorem col_price (C : Chart A h) (t : ℕ) [NeZero t] (a : I → ℤ) :
    prob (fun x : I → ZMod (modulus h t) =>
      ∃ w, rep x = C.Rᵀ *ᵥ (C.D *ᵥ a + (t:ℤ) • w)) ≤
      1/((t:ℝ)^Fintype.card I * h) := by
  let G := LinearMap.range ((t:ℤ) • C.Rᵀ).toLin'
  have hg (u : I → ℤ) : (modulus h t:ℤ) • u ∈ G := by
    obtain ⟨v,hv⟩ := C.hits u
    refine ⟨(t:ℤ) • v,?_⟩
    change ((t:ℤ) • C.Rᵀ) *ᵥ (t:ℤ) • v = _
    simp only [smul_mulVec,mulVec_smul,hv,smul_smul,modulus,Nat.cast_mul,sq,mul_assoc]
  refine (prob_mono ?_).trans ((quotient_uniform hg (C.Rᵀ *ᵥ C.D *ᵥ a)).trans_le ?_)
  · rintro x ⟨w,hw⟩
    refine ⟨w,?_⟩
    change ((t:ℤ) • C.Rᵀ) *ᵥ w = _
    rw [hw,mulVec_add,mulVec_smul,smul_mulVec,add_sub_cancel_left]
  rw [show Index G = _ from C.enlarged t (NeZero.pos _),Nat.cast_mul,Nat.cast_pow]

theorem pass_price (C : Chart A h) (t : ℕ) [NeZero t] (a : I → ℤ) :
    mean (fun x : I → ZMod (modulus h t) =>
      mean (fun d : ZMod (modulus h t) => ind (C.Pass t a (rep x) d.val))) ≤
      1/((t:ℝ)^Fintype.card I * h) * (1/(t:ℝ)^2) := by
  simp_rw [← prob_eq_mean]
  refine (mean_mono (fun x => C.diag_price t a (rep x))).trans ?_
  rw [mean_mul_const,← prob_eq_mean]
  exact mul_le_mul_of_nonneg_right (C.col_price t a) (by positivity)

theorem mass (C : Chart A h) (t : ℕ) [NeZero t] :
    (C.test t).mass ≤ 1 / ((h:ℝ)*t^2) := by
  unfold Orbit.Test.mass
  change mean (fun x : I → ZMod (modulus h t) =>
    mean (fun d : ZMod (modulus h t) => C.ways t (rep x) d.val)) ≤ _
  unfold ways
  simp_rw [mean_sum]
  refine (sum_le_sum fun a _ => C.pass_price t (rep a)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
  have hp : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have ht : (t:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

end Chart

end Bernoulli.Frame
