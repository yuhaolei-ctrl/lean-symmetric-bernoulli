module

public import Bernoulli.TestCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-column probability estimate for divisibility of the queried value
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {A : Sample (Fin m)} {v : Fin m → ZMod q} {k : ℕ} {y : ℝ}

def Hit (v : Fin m → ZMod q) (k : ℕ) (x : Fin m → Bool) :=
  walk ((addOrderOf v / k) • v) univ x = 0

omit [NeZero q] in
theorem hit_query (v : Fin m → ZMod q) (x : Fin m → Bool) (k : ℕ) :
    Hit v k x ↔ query (wordVec (ZMod q) x) ((addOrderOf v / k) • v) = 0 := by
  rw [Hit,← word_dot]
  rfl

theorem hit_down {i : ℕ} {x : Fin m → Bool} (hk : k ∣ addOrderOf v) (hi : i ∣ k)
    (h : Hit v k x) : Hit v i x := by
  rw [hit_query] at h ⊢
  rw [← factor_dot _ _ hi hk,h,smul_zero]

def BigHit (v : Fin m → ZMod q) (z : ℝ) (x : Fin m → Bool) :=
  ∃ k, k ∣ addOrderOf v ∧ z ≤ 10^6 * log k ∧ Hit v k x

theorem big_trim {z : ℝ} (hz : 0 ≤ z) {x : Fin m → Bool} (h : BigHit v z x) :
    ∃ i ∈ tests (addOrderOf v) z, Hit v i x := by
  obtain ⟨k,hk,hl,hh⟩ := h
  obtain ⟨i,hi,hd⟩ := trim hz (addOrderOf_pos _) hk hl
  exact ⟨i,hi,hit_down hk hd hh⟩

def Accepted (q : ℕ) [NeZero q] (n l u : ℕ) (A : Sample (Fin m)) :=
  ¬BitSingular A ∧ ∀ t ∈ Icc start (root l), ¬ Reject q n l u t A

theorem test_bound (h : Band n l u t) (ha : Accepted q n l u A)
    (hv : v ∈ nullGroup q A) (hk : k ∈ tests (addOrderOf v) ((l:ℝ)*length n t)) :
    prob (Hit v k) ≤ exp (-price n u t) := by
  obtain ⟨hd,hl⟩ := test_spec hk
  by_contra! hh
  apply ha.2 t (mem_Icc.mpr ⟨h.lo,h.hi⟩)
  refine ⟨ha.1,_,(nullGroup q A).nsmul_mem hv (addOrderOf v / k),?_,hh.le⟩
  rwa [order_slice _ hd]

theorem big_bound (h : Band n l u t) (ha : Accepted q n l u A)
    (hv : v ∈ nullGroup q A) (hd : addOrderOf v ≤ n.factorial)
    (hy : 0 ≤ y) (hn : y ≤ n) (he : log (addOrderOf v) ≤ y*l) :
    exp (10^22 * length n t) * prob (BigHit v ((l:ℝ)*length n t)) ≤
      exp (100*y*exp (-(10*(u:ℝ)))) := by
  have hu := prob_union_le (tests (addOrderOf v) ((l:ℝ)*length n t)) (Hit v)
    _ (fun _ hk => test_bound h ha hv hk)
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (length_nonneg n t)
  refine (mul_le_mul_of_nonneg_left ((prob_mono (fun _ => big_trim hz)).trans
    (hu.trans (mul_le_mul_of_nonneg_right (h.count hy hn (addOrderOf_pos _) hd he)
      (exp_pos _).le))) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,price]
  linarith only [h.basic,length_nonneg n t]

end Bernoulli.Profile
