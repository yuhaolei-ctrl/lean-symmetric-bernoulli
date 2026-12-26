module

public import Bernoulli.EdgeHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two tail estimates for the divisor tested at a single pivot
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

def Regular (q : ℕ) [NeZero q] (n l u : ℕ) (A : Sample (Fin m)) :=
  Accepted q n l u A ∧ Distributed q (Cube.height m (digits m) (digits (digits m))) A

structure Control (n l u : ℕ) (y : ℝ) (v : Fin m → ZMod q) : Prop where
  size : log (addOrderOf v) ≤ y*l
  ordinary : ∀ t ∈ Icc boost (root l),
    exp (boost * length n t) * prob (BigHit v ((l:ℝ)*length n t)) ≤
      exp (100*y*exp (-(10*(u:ℝ))))
  rare : prob (BigHit v ((l:ℝ)*length n boost)) ≤ exp (-0.67*n)

theorem boosted_bound (w : Range n l u) (ht : boost ≤ t) (h : Band n l u t) (ha : Accepted q n l u A)
    (hv : v ∈ nullGroup q A) (hd : addOrderOf v ≤ n.factorial)
    (hy : 0 ≤ y) (hn : y ≤ n) (he : log (addOrderOf v) ≤ y*l) :
    exp (boost * length n t) * prob (BigHit v ((l:ℝ)*length n t)) ≤
      exp (100*y*exp (-(10*(u:ℝ)))) := by
  have hu := prob_union_le (tests (addOrderOf v) ((l:ℝ)*length n t)) (Hit v)
    _ (fun _ hk => test_bound h ha hv hk)
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (length_nonneg n t)
  refine (mul_le_mul_of_nonneg_left ((prob_mono (fun _ => big_trim hz)).trans
    (hu.trans (mul_le_mul_of_nonneg_right (h.count hy hn (addOrderOf_pos _) hd he)
      (exp_pos _).le))) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,price]
  linarith only [h.basic,length_nonneg n t,
    mul_le_mul_of_nonneg_right (w.toll ht) (length_nonneg n t)]


theorem control (w : Range n l u) (hm : m ≤ n) (hn : 99*n ≤ 100*m)
    (ha : Regular q n l u A) (hv : v ∈ nullGroup q A)
    (hd : addOrderOf v ≤ n.factorial) (hy : 0 ≤ y) (hy' : y ≤ n)
    (he : log (addOrderOf v) ≤ y*l) : Control n l u y v := by
  refine ⟨he,fun t ht => ?_,?_⟩
  · have ht' := mem_Icc.mp ht
    exact boosted_bound w ht'.1 ⟨w.window,boost_start.trans ht'.1,ht'.2⟩ ha.1 hv hd hy hy' he
  let z := (l:ℝ)*length n boost
  have h (k : ℕ) (hk : k ∈ tests (addOrderOf v) z) : prob (Hit v k) ≤ exp (-0.69*m) := by
    obtain ⟨hd',hl⟩ := test_spec hk
    have hh := w.cutoff hm (by omega)
    refine ha.2 _ ((nullGroup q A).nsmul_mem hv (addOrderOf v / k)) ?_ 0
    rw [order_slice _ hd']
    unfold z at hl
    linarith only [hl,hh]
  have ht := prob_union_le _ _ _ h
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (length_nonneg n boost)
  refine (prob_mono (fun _ => big_trim hz)).trans (ht.trans ?_)
  have hc := w.many_tests (addOrderOf_pos _) hd
    (he.trans (mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg _)))
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hn' : 99*(n:ℝ) ≤ 100*m := by exact_mod_cast hn
  linarith only [hn',Nat.cast_nonneg (α := ℝ) n]

end Edge

end Bernoulli.Profile
