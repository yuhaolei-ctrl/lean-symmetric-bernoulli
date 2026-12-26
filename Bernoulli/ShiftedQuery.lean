module

public import Bernoulli.ShiftedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The divisibility test for an arbitrarily translated last column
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

def QueryHit (w : Fin n → ZMod q) (c : Fin n → ℤ) (k : ℕ) (x : Fin n → Bool) :=
  query (reduceVec q (intCol x+c)) ((addOrderOf w / k) • w) = 0

theorem query_test (_h : Band n l u t) (ha : ¬BitSingular A)
    (hf : ¬ FailsShift q n l u t A) (hw : w ∈ nullGroup q A)
    (hk : k ∈ tests (addOrderOf w) ((l:ℝ)*length n t)) :
    prob (QueryHit w c k) ≤ exp (-price n u t) := by
  obtain ⟨hd,hl⟩ := test_spec hk
  let v := (addOrderOf w / k) • w
  have he (x : Fin n → Bool) (hx : QueryHit w c k x) :
      walk v univ x = -(reduceVec q c ⬝ᵥ v) := by
    change reduceVec q (intCol x + c) ⬝ᵥ v = 0 at hx
    rw [Chart.reduce_add,reduce_word,add_dotProduct,word_dot] at hx
    exact eq_neg_of_add_eq_zero_left hx
  by_contra! hh
  refine hf ⟨ha,v,(nullGroup q A).nsmul_mem hw _,?_,_,hh.le.trans (prob_mono he)⟩
  unfold v
  rwa [order_slice _ hd]

theorem order_cap (hwnd : Window n l u) (ha : ¬BitSingular A) (hw : w ∈ nullGroup q A) :
    addOrderOf w ≤ n.factorial ∧ log (addOrderOf w) ≤ (n:ℝ)*l := by
  let K := nullGroup q A
  have hc : Nat.card K ≤ n.factorial := (null_le_det q ha).trans
    (intBits_det_le A)
  have hu := addOrderOf_dvd_natCard (⟨w,hw⟩ : K)
  rw [← AddSubgroup.addOrderOf_coe] at hu
  have h0 := Nat.le_of_dvd Nat.card_pos hu
  have ht : log (Nat.card K) ≤ n * (l:ℝ) := by
    have h1 := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (hc.trans (Nat.factorial_le_pow _)))
    rw [Nat.cast_pow,log_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((log_le_log
      (by linarith only [Size.npos hwnd] : (0:ℝ) < n)
      (show (n:ℝ) ≤ n+1 by linarith)).trans hwnd.log_upper) (Nat.cast_nonneg _))
  exact ⟨h0.trans hc,(log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _))
    (Nat.cast_le.mpr h0)).trans ht⟩

theorem query_cost (h : Band n l u t) (ha : ¬BitSingular A)
    (hf : ¬FailsShift q n l u t A) (hw : w ∈ nullGroup q A) (c : Fin n → ℤ) :
    exp (10^22 * length n t) *
      prob (fun x => ∃ k ∈ tests (addOrderOf w) ((l:ℝ)*length n t), QueryHit w c k x) ≤
      exp (100*n*exp (-(10*(u:ℝ)))) := by
  obtain ⟨hd,he⟩ := order_cap h.window ha hw
  have hu := prob_union_le (tests (addOrderOf w) ((l:ℝ)*length n t)) (QueryHit w c)
    _ (fun _ hk => query_test h ha hf hw hk)
  refine (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right (h.count (Nat.cast_nonneg n) le_rfl
      (addOrderOf_pos _) hd he) (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold Profile.price
  linarith only [h.basic,length_nonneg n t]

end Bernoulli.Frame
