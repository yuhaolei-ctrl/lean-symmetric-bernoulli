module

public import Bernoulli.ShiftedQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform exceptional set for the index of a shifted column
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

def IndexBad (l : ℕ) (z : ℝ) (c : Fin n → ℤ) (A : Sample (Fin n)) (x : Fin n → Bool) :=
  BitSingular A ∨ 3 * (l:ℝ) * z ≤ logIndex A (intCol x+c)

theorem index_bad_cond (h : Band n l u t) (ha : ¬BitSingular A)
    (hf : ¬FailsShift (full n) n l u t A)
    (hw : W (nullGroup (full n) A) 1 < 2 * (l:ℝ) * length n t)
    (hc : n * exp (-(10*(u:ℝ))) ≤ length n t) (c : Fin n → ℤ) :
    prob (IndexBad l (length n t) c A) ≤ exp (-length n t) := by
  obtain ⟨v,hv,hh⟩ := query_witness ha (covers ha)
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (length_nonneg n t)
  apply (mul_le_mul_iff_right₀ (exp_pos (10^22 * length n t))).mp
  refine (mul_le_mul_of_nonneg_left (prob_mono ?_) (exp_pos _).le).trans
    ((query_cost h ha hf hv c).trans ?_)
  · intro x hx
    have hi := hx.resolve_left ha
    obtain ⟨k,hk,hq,he⟩ := hh (intCol x+c)
    obtain ⟨i,hi',hd⟩ := Profile.trim h0 (addOrderOf_pos _) hk (by linarith only [hw,hi,he,h0])
    refine ⟨i,hi',?_⟩
    unfold QueryHit
    change query (reduceVec _ (intCol x + c)) _ = 0 at hq
    rw [← factor_dot _ _ hd hk,hq,smul_zero]
  · rw [← exp_add,exp_le_exp]
    linarith only [hc,length_nonneg n t]

theorem index_bad (h : Band n l u t) (hs : Safe n)
    (hc : n * exp (-(10*(u:ℝ))) ≤ length n t) (ha : allowance n u ≤ length n t)
    (c : Fin n → ℤ) :
    mean (fun A => prob (IndexBad l (length n t) c A)) ≤ 4 * exp (-length n t) := by
  let bad := fun A : Sample (Fin n) => BitSingular A ∨ FailsShift (full n) n l u t A ∨
    2 * (l:ℝ) * length n t ≤ W (nullGroup (full n) A) 1
  have hz := length_anti n start_pos h.lo
  have ht := length_nonneg n t
  have hx : 1000 ≤ n := by
    exact (by decide : 1000 ≤ 2^10).trans ((Nat.pow_le_pow_right (by decide)
      (by have := h.window.small; omega : 10 ≤ 200*u)).trans h.window.large)
  have hd : prob bad ≤ 3 * exp (-length n t) := by
    have h1 := (hs n (by omega)).trans (cap_rates hz hx).1
    have h2 := (fails_shift (full n) h le_rfl (by omega)).trans
      (exp_le_exp.mpr (show -(10*(n:ℝ)) ≤ -length n t by
        linarith only [hz,cost_ceiling n,ht]))
    have h3 := (profile_tail (full n) h.window hs hz).trans
      (exp_le_exp.mpr (show _ ≤ -length n t by linarith only [ha,ht]))
    exact (prob_or_le _ _).trans ((add_le_add h1 ((prob_or_le _ _).trans
      (add_le_add h2 h3))).trans_eq (by ring))
  have he (A : Sample (Fin n)) : prob (IndexBad l (length n t) c A) ≤
      ind (bad A) + exp (-length n t) := by
    by_cases hb : bad A
    · rw [ind_of_true hb]
      exact (prob_le_one _).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [ind_of_false hb,zero_add]
      simp only [bad,not_or,not_le] at hb
      exact index_bad_cond h hb.1 hb.2.1 hb.2.2 hc c
  refine (mean_mono he).trans ?_
  rw [mean_add,← prob_eq_mean,mean_const]
  linarith only [hd]

end Bernoulli.Frame
