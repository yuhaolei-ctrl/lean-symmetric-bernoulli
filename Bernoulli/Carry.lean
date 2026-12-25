module

public import Bernoulli.BranchEstimate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered binary carries of a finite character

The only nonzero carries occur in the half of the circle where the
real part of the character is nonpositive.
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod

variable {q : ℕ} [NeZero q]

noncomputable def loss (x : ZMod q) := 1 - (stdAddChar x).re

theorem loss_nonneg (x : ZMod q) : 0 ≤ loss x := sub_nonneg.mpr (char_bounds x).2
theorem loss_le (x : ZMod q) : loss x ≤ 2 := by
  unfold loss
  linarith only [(char_bounds x).1]

def carry (x : ZMod q) : ℤ := 2 * x.valMinAbs - (x+x).valMinAbs

theorem centered (x : ZMod q) : -(q:ℤ) < 2 * x.valMinAbs ∧ 2 * x.valMinAbs ≤ (q:ℤ) := by
  rw [mul_comm]
  exact ((valMinAbs_spec x _).mp rfl).2

theorem carry_range (x : ZMod q) : carry x ∈ ({0,(q:ℤ),-(q:ℤ)} : Finset ℤ) := by
  have hd : (q:ℤ) ∣ carry x := by
    apply (intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [carry,two_mul]
  have := centered x
  have := centered (x+x)
  obtain ⟨t,ht⟩ := hd
  have h : -2 * (q:ℤ) < (q:ℤ) * t ∧ (q:ℤ) * t < 2 * (q:ℤ) := by
    rw [← ht,carry]
    omega
  have hq := NeZero.pos q
  have hp : (0:ℤ) < q := by positivity
  have h1 : -2 < t := (mul_lt_mul_iff_right₀ hp).mp (by rw [mul_comm _ (-2)]; exact h.1)
  have h2 : t < 2 := (mul_lt_mul_iff_right₀ hp).mp (by rw [mul_comm _ (2:ℤ)]; exact h.2)
  rcases (show t = 0 ∨ t = 1 ∨ t = -1 by omega) with rfl|rfl|rfl <;> simp [ht]

theorem loss_large {x : ZMod q} (hx : carry x ≠ 0) : 1 ≤ loss x := by
  have hq := NeZero.pos q
  have h : q ≤ 4 * x.valMinAbs.natAbs := by
    by_contra! hn
    have ht : (x+x).valMinAbs = 2*x.valMinAbs := by
      apply (valMinAbs_spec _ _).mpr
      refine ⟨by simp [two_mul],?_⟩
      rw [Set.mem_Ioc]
      omega
    exact hx (sub_eq_zero.mpr ht.symm)
  have ha : 2 * |(x.valMinAbs:ℝ)| ≤ q := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (show 2 * x.valMinAbs.natAbs ≤ q by have := natAbs_valMinAbs_le x; omega)
  have hb : (q:ℝ) ≤ 4 * |(x.valMinAbs:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h
  have he : (stdAddChar x).re = Real.cos (2 * Real.pi * (x.valMinAbs:ℝ) / q) := by
    have hm := congrArg Complex.re (stdAddChar_coe (N := q) x.valMinAbs)
    rw [coe_valMinAbs,Complex.exp_re] at hm
    rw [hm]
    simp [Complex.div_re,Complex.div_im, Complex.normSq_eq_norm_sq]
    field_simp
  unfold loss
  rw [he,← Real.cos_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (by positivity : (0:ℝ) < q)]
  have ht := Real.cos_nonpos_of_pi_div_two_le_of_le
    (x := 2 * Real.pi * |(x.valMinAbs:ℝ)| / q)
    (by rw [le_div_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le])
    (by rw [div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le,
          mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) q)])
  linarith only [ht]

end Bernoulli.Spectrum
