module

public import Bernoulli.HugeGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The large-count tail with an invertible deletion and the unconditional upper gap
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

variable {B : Sample (Fin n)}

theorem exp_merge {a b c : ℝ} (hn : (100:ℝ) ≤ n) (ha : a+0.01 ≤ c) (hb : b+0.01 ≤ c) :
    exp (a*n) + exp (b*n) ≤ exp (c*n) := by
  have h1 : exp (a*n) ≤ exp (c*n-1) := exp_le_exp.mpr (by
    linarith only [hn,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) n)])
  have h2 : exp (b*n) ≤ exp (c*n-1) := exp_le_exp.mpr (by
    linarith only [hn,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)])
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem Range.n100 (w : Range n l u) : (100:ℝ) ≤ n := by linarith only [big_n w.window]

theorem open_bound (w : Range n l u) :
    prob (fun B : Sample (Fin n) => Huge B ∧ HasMinor B) ≤ exp (-0.61*n) := by
  have h := first_tail w (full n)
  have he := excess_small w.window
  rw [← neg_mul] at he
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans
    ((add_le_add he h).trans (exp_merge w.n100 (by norm_num) (by norm_num))))
  rintro B ⟨hb,hm⟩
  exact or_iff_not_imp_left.mpr fun h0 => ⟨hb.invertible,hm,huge_reach w hb h0⟩

def Overflow (B : Sample (Fin n)) := exp (0.54*n) < (branchCount B:ℝ)

theorem Overflow.huge (h : Overflow B) : Huge B := by
  have hb := log_lt_log (exp_pos _) h
  rw [log_exp] at hb
  have hs : (2:ℝ) ≤ start := by exact_mod_cast (by decide : 2 ≤ start)
  have ht := le_self_pow₀ (show (1:ℝ) ≤ start by linarith) (by decide : (16:ℕ) ≠ 0)
  have he : 2*length n start ≤ n := by
    exact (mul_le_mul_of_nonneg_right (hs.trans ht) (length_nonneg n start)).trans_eq
      (product_length start_pos n)
  unfold Huge
  linarith only [hb,he,Nat.cast_nonneg (α := ℝ) n]

theorem overflow_bound (w : Range n l u) (ws : Cube.Scale n l u) :
    prob (Overflow (n := n)) ≤ exp (-0.95*n) := by
  have he := excess_small w.window
  rw [← neg_mul] at he
  have h1 := high_tail w (full n)
  have h2 := Cube.cube_tail ws (full n)
  have h3 := (prob_or_le _ _).trans ((add_le_add h1 h2).trans
    (exp_merge (c := -0.97) w.n100 (by norm_num) (by norm_num)))
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans
    ((add_le_add he h3).trans (exp_merge w.n100 (by norm_num) (by norm_num))))
  intro B hb
  have h := Overflow.huge hb
  refine or_iff_not_imp_left.mpr fun he' => or_iff_not_imp_left.mpr fun hr => ⟨h.invertible,?_⟩
  intro hd
  exact (not_le.mpr (show exp (0.54*n) < (branchCount B:ℝ) from hb)) (huge_gap w h he' (fun h0 => hr ⟨h.invertible,h0⟩) hd)

end Edge

end Bernoulli.Profile
