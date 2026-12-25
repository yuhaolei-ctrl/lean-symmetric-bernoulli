module

public import Bernoulli.BandMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic gap forced by the size of the dual group
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

variable {V : AddSubgroup (I → ZMod q)} {g w s : ℝ} {m : ℕ}

theorem gap_bands (hg : 1 ≤ g) (h : Z V (1/16) * exp (-g) < Z V (1/8)) :
    mass V (1/8) ≤ (#(band V (32*g)):ℝ) * exp g ∧
    (#(band V (10*(32*g))):ℝ) ≤ (#(band V (32*g)):ℝ) * exp (22*g) := by
  unfold Z at h
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (members_pos _)] at h
  have h2 : 2 ≤ exp g := by linarith only [add_one_le_exp g,hg]
  have h3 : 2 * exp (-g) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact h2
  have h4 : 2 * (mass V (1/16) * exp (-(((1/8:ℝ)-1/16)*(32*g)))) ≤ mass V (1/8) := by
    rw [show -(((1/8:ℝ)-1/16)*(32*g)) = -g + -g by ring,exp_add]
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_pos (mass_pos V (1/16)) (exp_pos (-g))).le,h]
  have h5 : mass V (1/8) ≤ (#(band V (32*g)):ℝ) * exp g := by
    linarith only [h4,mass_le_band V (32*g) (t := 1/8) (u := 1/16) (by norm_num) (by norm_num),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) #(band V (32*g)))]
  have h6 := mul_le_mul_of_nonneg_right (h.le.trans h5) (exp_pos g).le
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at h6
  refine ⟨h5,(band_le_mass V _ (t := 1/16) (by norm_num)).trans
    ((mul_le_mul_of_nonneg_right h6 (exp_pos _).le).trans_eq ?_)⟩
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem gap_card [DecidableEq I] {B : Sample I} (hm : Fintype.card I < 2^m)
    (hB : ¬BitSingular B) (hw : 1 ≤ w) (hg : 1 ≤ g)
    (hb : ∀ x ∈ V, binary (ZMod q) B *ᵥ x = 0)
    (h : Z V (1/16) * exp (-g) < Z V (1/8)) :
    mass V (1/8) ≤ exp (g + m * (2 * Fintype.card I * exp (-w) + 150*w*g)) := by
  obtain ⟨h1,h2⟩ := gap_bands hg h
  have h0 : 0 < (#(band V (32*g)):ℝ) := pos_of_mul_pos_left ((mass_pos V _).trans_le h1)
    (exp_pos _).le
  have hc := band_chain (V := V) (R := 32*g) hm hB (zero_le_one.trans hw) hb
  have he := hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _)
    (exp_pos _).le)
  rw [pow_succ,mul_pow] at he
  have ht : (#(band V (32*g)):ℝ) ≤ exp (22*g)^m *
      exp (m * (2 * Fintype.card I * exp (-w) + w * (4 * (32*g)))) := by
    apply le_of_mul_le_mul_left _ (pow_pos h0 m)
    rwa [← mul_assoc]
  refine h1.trans ((mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_)
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
    (mul_nonneg (sub_nonneg.mpr hw) (zero_le_one.trans hg))]

theorem gap [DecidableEq I] {B : Sample I} (hm : Fintype.card I < 2^m)
    (hB : ¬BitSingular B) (hw : 1 ≤ w) (hg : 1 ≤ g)
    (hb : ∀ x ∈ V, binary (ZMod q) B *ᵥ x = 0)
    (hs : 1 ≤ Z V (1/8) * exp s)
    (hsize : s + g + m * (2 * Fintype.card I * exp (-w) + 150*w*g) <
      log (#(members V):ℝ)) :
    Z V (1/8) ≤ Z V (1/16) * exp (-g) := by
  by_contra! hn
  have h := gap_card hm hB hw hg hb hn
  rw [Z,div_mul_eq_mul_div,le_div_iff₀ (members_pos V),one_mul] at hs
  have hd := hs.trans (mul_le_mul_of_nonneg_right h (exp_pos s).le)
  rw [← exp_add,← log_le_iff_le_exp (members_pos V)] at hd
  linarith only [hsize,hd]

end Bernoulli.Spectrum
