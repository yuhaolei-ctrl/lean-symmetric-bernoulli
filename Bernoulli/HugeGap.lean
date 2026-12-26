module

public import Bernoulli.HugeColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large noncyclic profile forces a long test unless many layers are large
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

variable {B : Sample (Fin n)}

theorem Range.height_low (w : Range n l u) : 1 ≤ Cube.height n l u := by
  have hu := w.window.small
  have ht : (u:ℝ) ≤ l := by linarith only [Size.largel w.window,w.window.u_real]
  rw [Cube.height,le_div_iff₀ (by positivity : (0:ℝ) < u)]
  linarith only [ht,mul_le_mul_of_nonneg_right (Size.npos w.window) (Nat.cast_nonneg (α := ℝ) l)]

theorem Range.height_high (w : Range n l u) : Cube.height n l u ≤ l * length n start := by
  have hu := w.window.small
  have hp := start_pos
  have ht : (start:ℝ)^16 ≤ u := by
    linarith only [room,Nat.cast_le (α := ℝ) |>.mpr w.boost_le,
      show 0 ≤ (start:ℝ)^16 by positivity]
  rw [Cube.height,length,← mul_div_assoc,div_le_div_iff₀
    (by positivity : (0:ℝ) < u) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ)*l by positivity)]

theorem Range.high_charge (w : Range n l u) :
    boost * ((high:ℝ) * (2 * Cube.height n l u + 1)) ≤ n * (l:ℝ) := by
  have hu := w.window.small
  have he : 3*(high:ℝ)*boost ≤ u := by
    linarith only [w.big,show 0 ≤ (high:ℝ)*boost by positivity,Nat.cast_nonneg (α := ℝ) boost]
  have ht : Cube.height n l u * u = n*(l:ℝ) := by
    rw [Cube.height,div_mul_cancel₀ _ (by positivity : (u:ℝ) ≠ 0)]
  linarith only [ht,mul_le_mul_of_nonneg_left he (zero_le_one.trans w.height_low),
    mul_le_mul_of_nonneg_left w.height_low (show 0 ≤ (high:ℝ)*boost by positivity)]

theorem huge_gap (w : Range n l u) (h : Huge B) (he : ¬BranchExcess l u B)
    (hr : ¬Reaches (full n) l high B)
    (hd : Distributed (full n) (Cube.height n l u) B) :
    (branchCount B:ℝ) ≤ exp (0.54*n) := by
  let K := nullGroup (full n) B
  obtain ⟨v,hv⟩ := (pivot_best K 1).realized
  rw [← AddSubgroup.addOrderOf_coe] at hv
  refine branch_gap w.window h.invertible (covers h.invertible)
    w.height_high hd v.property ?_
  rw [hv]
  by_contra! hh
  have ht := mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℝ) high)
  have h1 := mul_le_mul_of_nonneg_left (growth K) (Nat.cast_nonneg (α := ℝ) boost)
  have h2 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) boost)
  unfold Reaches at hr
  unfold K at h1 h2
  linarith only [h1,h2,w.high_charge,hr,huge_W w h he,show 0 ≤ (n:ℝ)*l by positivity]

end Edge

end Bernoulli.Profile
