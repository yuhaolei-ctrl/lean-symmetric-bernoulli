module

public import Bernoulli.QuietPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical entries determine the root mean square of a column
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {ht : Table A u K R}
set_option maxHeartbeats 500000

def Sharp (A : Sample (Pos n)) (u : Full n) (K : ℝ) (k i j : Pos n) :=
  rms (col A u k i) ≤ K^3 * |link A u k i j| ∧
  |link A u k i j| ≤ K^3 * rms (col A u k i)

theorem link_le_col (hK : 0 < K) (hj : Regular K u j) (A : Sample (Pos n)) (k i : Pos n) :
    |link A u k i j| ≤ K * |col A u k i j| := by
  rw [col_value (hj.ne hK),abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (hj.weight hK) (abs_nonneg (link A u k i j))]

theorem col_le_link (hK : 0 < K) (hj : Regular K u j) (A : Sample (Pos n)) (k i : Pos n) :
    |col A u k i j| ≤ K * |link A u k i j| := by
  rw [col_value (hj.ne hK),abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hj.2 (abs_nonneg _)

theorem Family.sharp_many (H : Family A u K τ) (hk : Regular K u k) (hi : Regular K u i)
    (hne : k ≠ i) (hS : S ⊆ pool K u) :
    Mostly (2 * (τ * sizeR n)) S (Sharp A u K k i) := by
  have hp := H.range.pos
  have hn := H.col_ne (hk.ne hp) (hi.ne hp) hne.symm
  have hl : Mostly (τ * sizeR n) S (fun j => rms (col A u k i) ≤ K^3 * |link A u k i j|) := by
    apply mostly_of_test
    intro T ht hb
    apply le_of_lt
    refine H.few_low hk (H.col_local (hk.ne hp) (hi.ne hp)) hn ?_
    intro j hj
    rw [le_div_iff₀ (by positivity)]
    have hc := col_le_link hp (in_pool.mp (hS (ht hj))) A k i
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg K),lt_of_not_ge (hb j hj)]
  have hu : Mostly (τ * sizeR n) S (fun j => |link A u k i j| ≤ K^3 * rms (col A u k i)) := by
    apply mostly_of_test
    intro T ht hb
    refine H.range.few_high hn ?_
    intro j hj
    apply le_of_mul_le_mul_left _ hp
    have hc := link_le_col hp (in_pool.mp (hS (ht hj))) A k i
    have h2 := mul_le_mul_of_nonneg_right (H.range.pow (by decide : 2 ≤ 3)) (rms_nn (col A u k i))
    linarith only [hc,h2,lt_of_not_ge (hb j hj)]
  rw [two_mul]
  exact hl.both hu

theorem Sharp.pos (h : Sharp A u K k i j) (H : Family A u K τ) (hk : Regular K u k)
    (hi : Regular K u i) (hne : k ≠ i) : 0 < |link A u k i j| := by
  have hp := H.range.pos
  have hu := rms_pos (H.col_ne (hk.ne hp) (hi.ne hp) hne.symm)
  exact pos_of_mul_pos_right (hu.trans_le h.1) (by positivity)

end Bernoulli.Pole
