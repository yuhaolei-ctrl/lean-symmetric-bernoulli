module

public import Bernoulli.WeightPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of simultaneous Fourier tests
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

def slots (n l u : ℕ) := n / (l*u^4)

noncomputable def grain (n u : ℕ) := (n:ℝ)/(10*u^3)

def boxT (l k : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => tones l

@[simp] theorem mem_boxT {k : ℕ} {t : Fin k → ℤ} :
    t ∈ boxT l k ↔ ∀ i, |t i| ≤ (Freq l:ℤ) := by
  simp [boxT,Fintype.mem_piFinset]

namespace Scale

variable (w : Scale n l u)
include w

theorem grain_high : 10^20 * (l:ℝ) ≤ grain n u := by
  have hp := w.up
  rw [grain,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (w.pow (a := 3) (by decide))
    (Nat.cast_nonneg (α := ℝ) l)
  linarith only [he,w.high (k := 3) (by decide),
    mul_le_mul_of_nonneg_right w.hl (sq_nonneg (l:ℝ)),sq_nonneg (l:ℝ)]

theorem grain_big : 10 ≤ grain n u := by linarith only [w.grain_high,w.hl]

theorem slot_bound :
    (l:ℝ)*u^4*slots n l u ≤ n ∧ (n:ℝ) ≤ 2*(l:ℝ)*u^4*slots n l u := by
  refine ⟨by exact_mod_cast Nat.mul_div_le n (l*u^4),?_⟩
  have hh : 2*(l:ℝ)*u^4 ≤ n := by
    have he := mul_le_mul_of_nonneg_left (w.pow (a := 4) (by decide))
      (Nat.cast_nonneg (α := ℝ) l)
    linarith only [he,w.high (k := 3) (by decide),
      mul_le_mul_of_nonneg_right w.hl (sq_nonneg (l:ℝ)),sq_nonneg (l:ℝ)]
  have hp : 0 < l*u^4 := Nat.mul_pos w.lp (pow_pos w.up _)
  have ht : n < (slots n l u+1)*(l*u^4) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hi : (n:ℝ) < (slots n l u+1:ℝ)*(l*u^4) := by exact_mod_cast ht
  linarith only [hi,hh]

theorem slots_cost : 2*10^13*(l:ℝ)*slots n l u ≤ grain n u := by
  have hp := w.up
  rw [grain,le_div_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_right w.hu
    (show 0 ≤ (l:ℝ)*slots n l u*u^3 by positivity)
  linarith only [ht,w.slot_bound.1,show 0 ≤ (l:ℝ)*slots n l u*u^3 by positivity]

theorem boxT_cost : (#(boxT l (slots n l u)):ℝ) ≤ exp (grain n u) := by
  simp only [boxT,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) w.tones_le _).trans ?_
  rw [← Real.exp_nat_mul,exp_le_exp]
  linarith only [w.slots_cost]

theorem grain_sep {r : ℕ} (hr : (n:ℝ) ≤ (r:ℝ)*u^3) : exp (5*grain n u) ≤ 2^r := by
  have hp := w.up
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  refine le_trans (b := (r:ℝ)/2) ?_ ?_
  · rw [grain,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
    linarith only [hr]
  linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) r),
    Nat.cast_nonneg (α := ℝ) r]

end Scale

end Bernoulli.Cube
