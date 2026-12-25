module

public import Bernoulli.WordCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A small index would force near-total isotropy
-/

@[expose] public section

namespace Bernoulli.Parity

def depth (l : ℕ) := l/100

namespace Window

variable {n l u s r t : ℕ} {z : ℝ} (w : Window n l u)
include w

theorem depth_large : 100000000000000000000 * u ≤ depth l ∧ l ≤ 200 * depth l := by
  have := w.linear
  have := w.small
  unfold depth
  omega

theorem depth_pos : 0 < depth l := by
  have := w.depth_large
  have := w.small
  omega

theorem rank_deficit (hr : (n:ℝ) ≤ r * ((2:ℝ)^u)^2)
    (hs : s ≤ r) (ht : r ≤ 20000000000 * t)
    (hz : 1000000000000000 * z ≤ (depth l:ℝ)*r)
    (hw : depth l * digitLog r (5*u) ≤
      s * wordAlphabet (wordLength (5*u) (depth l)) + paritySpend n u + 3*z) :
    8 * (r-s) ≤ t := by
  have h1 := w.word_count hr (show depth l ≤ l from Nat.div_le_self _ _)
  have h2 := w.word_spend hr
  have h3 := mul_le_mul_of_nonneg_left (word_alphabet u (depth l)) (Nat.cast_nonneg (α := ℝ) s)
  have h4 : (1/2:ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith only [this]
  have h5 := Nat.cast_le (α := ℝ) |>.mpr hs
  have hn := Nat.cast_nonneg (α := ℝ) (depth l)
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hn (sub_nonneg.mpr h5))
  have h7 : (depth l:ℝ) * (r-s:ℝ) ≤ 222*r*u + 6*z := by
    linarith only [h1,h2,h3,h5,h6,hw,mul_le_mul_of_nonneg_right h5
      (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_left w.u_real (Nat.cast_nonneg (α := ℝ) r)]
  have h8 : 100000000000000000000 * (u:ℝ) ≤ depth l := by exact_mod_cast w.depth_large.1
  have h9 : (r:ℝ) ≤ 20000000000 * t := by exact_mod_cast ht
  have he : 8 * ((r:ℝ)-s) ≤ t := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr w.depth_pos)
    linarith only [h7,hz,mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left h9 hn,mul_nonneg hn (Nat.cast_nonneg (α := ℝ) r)]
  have ht : 8 * ((r-s:ℕ):ℝ) ≤ t := by rwa [Nat.cast_sub hs]
  exact_mod_cast ht

end Window

end Bernoulli.Parity
