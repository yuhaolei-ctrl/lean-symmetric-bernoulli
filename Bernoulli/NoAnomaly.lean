module

public import Bernoulli.TwoQuad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injectivity on the ordinary coordinates of bounded integral images
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open Filter
set_option exponentiation.threshold 3000
variable {N : ℕ}
variable {v' v₀ : ℕ} {U : Sample (Twice (Fin n))} {j : Twice (Fin n)}
variable {Y Z : Twice (Fin n) → ℝ}

theorem quad_loss (hz : Zone n l u) :
    (1/2:ℝ)^((n+2)/4398046511104) ≤ exp (-band n u 1) := by
  have hn : (n:ℝ) ≤ 10^15 * (((n+2)/4398046511104:ℕ):ℝ) := by
    have := hz.huge
    exact_mod_cast (show n ≤ 10^15 * ((n+2)/4398046511104) by omega)
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  linarith only [ZoneBounds.spare hz,hn,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) ((n+2)/4398046511104)),band_pos n u 1]

theorem anomaly_cost (hz : Zone n l u) (h : QuadRate (n+2)) :
    prob (Anomaly n) ≤ exp (-band n u 36) := by
  refine (anomaly_price h).trans ((mul_le_mul (stuff_card hz) (quad_loss hz)
    (by positivity) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [hz.band_step 35,band_pos n u 36,
    band_anti (n := n) (u := u) (by decide : 1 ≤ 35)]

theorem over_bits (B : Sample I) : over (intBits B) = bits B := cast_bits B

theorem shock_zero (ha : ¬Anomaly n U) (hu : ¬BitSingular U)
    (hi : over (intBits U) *ᵥ Y = realVec (shock (a,b)))
    (hh : |a| ≤ (4*(Reverse.radius n:ℤ)+1)) (hk : |b| ≤ (4*(Reverse.radius n:ℤ)+1))
    (hw : Whole (form (intBits U) Y Y))
    (he : |form (intBits U) Y Y| ≤ 4*(Reverse.radius n:ℝ)+1) : Y = 0 := by
  have hi' := over_injective (int_det_ne hu)
  by_cases hz : shock (I := Fin n) (a,b) = 0
  · apply hi'
    rw [hi,hz,mulVec_zero]
    funext i
    exact Int.cast_zero
  exfalso
  obtain ⟨c,hc⟩ := hw
  have ha' : a ∈ bins (Reverse.radius n) := mem_box.mpr (by push_cast; exact hh)
  have hb' : b ∈ bins (Reverse.radius n) := mem_box.mpr (by push_cast; exact hk)
  have hc' : c ∈ bins (Reverse.radius n) := by
    rw [← hc] at he
    apply mem_box.mpr
    rw [← Int.cast_le (R := ℝ),Int.cast_abs]
    push_cast
    exact he
  apply ha
  refine ⟨a,b,c,ha',hb',hc',hz,hu,?_⟩
  rw [hc,form,← hi,over_bits,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),
    one_mulVec,dotProduct_comm]

end Bernoulli.Exchange
