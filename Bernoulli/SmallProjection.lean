module

public import Bernoulli.ProjectionFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower tails for projection lengths

Each step costs at most two dimensions. For one of the two values
of a chosen bit the squared projection allowance drops by at least a.
-/

@[expose] public section

namespace Bernoulli.Bulk

open Module

variable {I : Type} [Fintype I] {V : Space I} {a : ℝ} {m : ℕ}

theorem projection_iter (ha : 0 < a) (k j : ℕ)
    (hd : (Fintype.card I:ℝ) * (4*a) + 2 * k ≤ finrank ℝ V) :
    prob (Small V (j*a)) ≤ (2:ℝ)^j * (3/4:ℝ)^k := by
  classical
  induction k generalizing V j with
  | zero =>
    rw [pow_zero,mul_one]
    exact (prob_le_one _).trans (one_le_pow₀ (by norm_num))
  | succ k ih =>
    rw [Nat.cast_succ] at hd
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
      (show 0 ≤ 4 * a by positivity)
    have hv : (0:ℝ) < finrank ℝ V := by linarith only [hd,h0,Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨i,v,hv,he,hl⟩ := leverage (a := 4*a) (V := V)
      (by linarith only [hd,Nat.cast_nonneg (α := ℝ) k]) (Nat.cast_pos.mp hv)
    let W := slice V v i
    have hh : (finrank ℝ V:ℝ) ≤ finrank ℝ W + 2 := by exact_mod_cast slice_rank V v i
    have hw : (Fintype.card I:ℝ) * (4*a) + 2 * k ≤ finrank ℝ W := by linarith only [hd,hh]
    have ht := projection_step hv he hl (j*a)
    have hp : 2 * prob (Small W (j*a-a)) ≤ (2:ℝ)^j * (3/4:ℝ)^k := by
      cases j with
      | zero =>
        rw [prob_of_empty (P := Small W ((0:ℕ)*a-a)) (by
          intro x hx
          have := hx.nonneg
          simp only [Nat.cast_zero,zero_mul,zero_sub] at this
          linarith only [this,ha]),mul_zero]
        positivity
      | succ j =>
        rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right,pow_succ]
        linarith only [ih j hw]
    rw [pow_succ]
    unfold W at hp hw
    linarith only [ht,hp,ih j hw]

theorem projection_tail (ha : 0 < a) (hs : (Fintype.card I:ℝ) * a ≤ m)
    (hd : 20*m ≤ finrank ℝ V) :
    prob (Small V (m*a)) ≤ (1/2:ℝ)^m := by
  refine (projection_iter ha (8*m) m ?_).trans ?_
  · have hh : 20 * (m:ℝ) ≤ (finrank ℝ V:ℝ) := by exact_mod_cast hd
    push_cast
    linarith only [hs,hh]
  · rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Bernoulli.Bulk
