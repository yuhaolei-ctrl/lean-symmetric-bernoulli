module

public import Bernoulli.TrimTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the cost of the divisor tests
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}

namespace Band

variable (h : Band n l u t)
include h

theorem ample : (root l:ℝ)*l ≤ length n t := by
  have hp := h.pos
  have ha := Size.root_one h.window
  have hl : (l:ℝ) ≤ root l := by linarith only [Size.root_cost h.window,Nat.cast_nonneg (α := ℝ) l]
  rw [length,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (root l:ℝ)*root l*(root l:ℝ)^16 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) (pow_le_pow_left₀
        (by positivity) (Nat.cast_le.mpr h.hi) _) (by positivity) (by positivity)
    _ = (root l:ℝ)^18 := by ring
    _ ≤ _ := (pow_le_pow_right₀ ha (show (18:ℕ) ≤ 19 by decide)).trans (Size.root_low h.window)

theorem mild : (n:ℝ)*exp (-(t:ℝ)) ≤ length n t := by
  have ht := h.pos
  rw [exp_neg,← div_eq_mul_inv,length]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
  have h1 := add_one_le_exp ((t:ℝ)/32)
  have hs : (t:ℝ) ≤ exp (t/32)^2 := by
    have hg : (1024:ℝ) ≤ t := by linarith only [h.big]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (t:ℝ)/32+1) h1 2,
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) t), Nat.cast_nonneg (α := ℝ) t]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 16).trans_eq ?_
  rw [← pow_mul,← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tariff_cost {y : ℝ} (hy : 0 ≤ y) (hn : y ≤ n) :
    y*exp (-tariff u t) ≤ length n t + y*exp (-(10*(u:ℝ))) := by
  rcases le_total (t:ℝ) (10*u) with he|he
  · rw [tariff,min_eq_left he]
    exact ((mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans h.mild).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [tariff,min_eq_right he]
    exact le_add_of_nonneg_left (length_nonneg _ _)

theorem basic : length n t ≤ tariff u t * length n t :=
  le_mul_of_one_le_left (length_nonneg _ _) h.tariff_one

theorem count {y : ℝ} (hy : 0 ≤ y) (hn : y ≤ n)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ n.factorial) (he : log d ≤ y*l) :
    (#(tests d ((l:ℝ)*length n t)):ℝ) ≤
      exp (1000 * tariff u t * length n t + 100 * y * exp (-(10*(u:ℝ)))) := by
  let b := 500 * tariff u t * length n t + 100 * y * exp (-(10*(u:ℝ)))
  have h1 : (#(small d ((l:ℝ)*length n t)):ℝ) ≤ exp b := by
    refine (small_count h.window h.tariff_one he).trans (exp_le_exp.mpr ?_)
    unfold b
    linarith only [h.ample,h.tariff_cost hy hn,h.basic,length_nonneg n t]
  have h2 : (#d.primeFactors:ℝ) ≤ exp b := by
    have hp : 0 < (n:ℝ) := by linarith only [Size.npos h.window]
    have hh : (#d.primeFactors:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast factor_card hd.ne' hd'
    apply hh.trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    have hu := h.window.log_upper
    have hlog := log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)
    unfold b
    push_cast
    linarith only [hlog,hu,h.long,h.basic,Nat.cast_nonneg (α := ℝ) l,
      mul_nonneg hy (exp_pos (-(10*(u:ℝ)))).le]
  unfold tests
  have hh := (card_filter_le _ (fun i : ℕ => (l:ℝ)*length n t ≤ 10^6*log i)).trans
    (card_union_le (small d (l*length n t)) d.primeFactors)
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul]
  have h4 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold b
  linarith only [h.long,h.basic,Size.positive h.window]

end Band

end Bernoulli.Profile
