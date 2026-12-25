module

public import Bernoulli.AmplifyMass
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two lazy random walks on the prime field

The step distributions are supported on zero and the two signs. Their
nonzero probabilities are 1/4 and 1/64. Only the real parts of the
additive characters enter the comparison.
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod
open scoped Pointwise

variable {q : ℕ} [NeZero q]

/-- The elementary real Fourier multiplier of a signed step
taken with probability p. -/
noncomputable def multiplier (p : ℝ) (x : ZMod q) : ℝ :=
  1 - p * (1 - (stdAddChar x).re)

noncomputable def fast (x : ZMod q) : ℝ := multiplier (1/4) x
noncomputable def slow (x : ZMod q) : ℝ := multiplier (1/64) x

theorem char_norm (x : ZMod q) : ‖stdAddChar x‖ = 1 := Circle.norm_coe (toCircle x)

theorem char_pyth (x : ZMod q) :
    (stdAddChar x).re^2 + (stdAddChar x).im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,char_norm,one_pow]

theorem char_bounds (x : ZMod q) : -1 ≤ (stdAddChar x).re ∧ (stdAddChar x).re ≤ 1 := by
  rw [← abs_le,← char_norm x]
  exact Complex.abs_re_le_norm _

theorem fast_range (x : ZMod q) : 0 ≤ fast x ∧ fast x ≤ 1 := by
  unfold fast multiplier
  constructor <;> linarith only [(char_bounds x).1,(char_bounds x).2]

theorem fast_le_slow (x : ZMod q) : fast x ≤ slow x := by
  unfold fast slow multiplier
  linarith only [(char_bounds x).2]

theorem slow_nonneg (x : ZMod q) : 0 ≤ slow x := (fast_range x).1.trans (fast_le_slow x)

theorem char_add_bound (x y : ZMod q) :
    1 - (stdAddChar (x+y)).re ≤
      2 * (1 - (stdAddChar x).re) + 2 * (1 - (stdAddChar y).re) := by
  rw [AddChar.map_add_eq_mul,Complex.mul_re]
  nlinarith only [char_pyth x,char_pyth y,
    sq_nonneg ((stdAddChar x).re + (stdAddChar y).re - 2),
    sq_nonneg ((stdAddChar x).im - (stdAddChar y).im)]

theorem fast_pair (x y : ZMod q) :
    Real.sqrt (fast x) * Real.sqrt (fast y) ≤ slow (x+y)^2 := by
  have h : Real.sqrt (fast x) * Real.sqrt (fast y) ≤ (fast x + fast y) / 2 := by
    nlinarith only [Real.sq_sqrt (fast_range x).1,Real.sq_sqrt (fast_range y).1,
      sq_nonneg (Real.sqrt (fast x) - Real.sqrt (fast y))]
  refine h.trans ?_
  unfold fast slow multiplier
  nlinarith only [char_add_bound x y, (char_bounds x).2,(char_bounds y).2,
    sq_nonneg (1 - (stdAddChar (x+y)).re)]

/-- Frequencies for which the real part is larger than 3/4. -/
noncomputable def preferred (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun x => 3/4 < (stdAddChar x).re

@[simp] theorem mem_preferred {x : ZMod q} :
    x ∈ preferred q ↔ 3/4 < (stdAddChar x).re := by simp [preferred]

theorem preferred_small (hq : q.Prime) : 2 * #(preferred q) ≤ q+1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ∑ x : ZMod q, (stdAddChar x).re = 0 := by
    have h := AddChar.sum_mulShift (1 : ZMod q) (isPrimitive_stdAddChar q)
    rw [← Complex.re_sum]
    simpa using congrArg Complex.re h
  obtain ⟨t,ht⟩ : ∃ t : ZMod q, (stdAddChar t).re ≤ 0 := by
    by_contra! hp
    exact (ne_of_gt (sum_pos (fun i _ => hp i) univ_nonempty)) hzero
  have hn : t ∉ preferred q + preferred q := by
    intro he
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp he
    rw [mem_preferred] at hx hy
    rw [AddChar.map_add_eq_mul,Complex.mul_re] at ht
    have hxy := mul_lt_mul_of_pos_left hy (by linarith : 0 < (stdAddChar x).re)
    nlinarith only [ht,hxy,hx,hy,char_pyth x,char_pyth y,
      sq_nonneg ((stdAddChar x).im - (stdAddChar y).im)]
  have hlt := card_lt_univ_of_notMem hn
  rw [ZMod.card] at hlt
  have he : (preferred q).Nonempty := ⟨0,by
    rw [mem_preferred,AddChar.map_zero_eq_one,Complex.one_re]
    norm_num⟩
  have h := ZMod.cauchy_davenport hq he he
  omega

theorem fast_discount : Discount (preferred q) (fun x => Real.sqrt (fast x)) where
  nonneg _ := Real.sqrt_nonneg _
  le_one x := Real.sqrt_le_one.mpr (fast_range x).2
  outside := by
    intro x hx
    rw [mem_preferred,not_lt] at hx
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by unfold fast multiplier; linarith⟩

end Bernoulli
