module

public import Bernoulli.CyclicSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small orders in the quadratic difference
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Matrix Parity

variable {n l u q : ℕ} [NeZero q] {A : Sample (Fin n)} {z : ℝ}
  {v : Fin n → ZMod q} {S : Finset (Fin n)}

theorem det_budget (w : Window n l u) (hA : ¬ BitSingular A) (q : ℕ) [NeZero q] :
    log (Nat.card (nullGroup q A)) ≤ (n:ℝ)*l := by
  have hu := ((null_le_det q hA).trans (intBits_det_le A)).trans (Nat.factorial_le_pow _)
  have hh := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,log_pow] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (log_le_log (by linarith only [Size.npos w] : (0:ℝ) < n)
    (by linarith : (n:ℝ) ≤ n+1)).trans w.log_upper

theorem rare_count (w : Window n l u) (hc : z ≤ l * length n start)
    {d : ℕ} (hd : log d ≤ (n:ℝ)*l) :
    (#(small d z):ℝ) ≤ exp (0.0001*n) := by
  have hb : Band n l u start := ⟨w,le_refl _,start_le w⟩
  have hs : small d z ⊆ small d (l*length n start) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hc⟩
  have h1 : exp (-100) ≤ (1/10^10:ℝ) := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    have hh : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have he := pow_le_pow_left₀ (by norm_num) hh 100
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith only [he]
  refine (Nat.cast_le.mpr (card_le_card hs)).trans
    ((small_count w (by norm_num : (1:ℝ) ≤ 100) hd).trans (exp_le_exp.mpr ?_))
  linarith only [hb.ample,cost_ceiling n,mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg (α := ℝ) n),Size.npos w]

def LightDifference (v : Fin n → ZMod q) (d : ℕ) (z : ℝ) (a b : S → Bool) :=
  ∃ k ∈ small d z, walk ((k*2) • v) univ (base S a) = walk ((k*2) • v) univ (base S b)

theorem light_bound (w : Window n l u) (hc : z ≤ l * length n start)
    (h : Distributed q z A) (hv : v ∈ nullGroup q A)
    (ht : 2*z + 1 ≤ log (addOrderOf v))
    (hs : 2*(n - #S) ≤ n+1) {d : ℕ} (hd : log d ≤ (n:ℝ)*l) (b : S → Bool) :
    prob (fun a => LightDifference v d z a b) ≤ exp (-0.33*n) := by
  let f := fun (k : ℕ) (a : S → Bool) => walk ((k*2) • v) univ (base S a)
  have hu (k : ℕ) (hk : k ∈ small d z) : prob (fun a => f k a = f k b) ≤ exp (-0.34*n) := by
    obtain ⟨hkd,hl⟩ := mem_filter.mp hk
    have hp := Nat.pos_of_mem_divisors hkd
    have he := order_scale v (k*2) (by positivity)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by norm_num)] at he
    exact fixed_small w h ((nullGroup q A).nsmul_mem hv (k*2))
      (by linarith only [he,hl,ht,log_two_lt_d9]) hs (f k b)
  refine (prob_union_le _ (fun k a => f k a = f k b) _ hu).trans ?_
  refine (mul_le_mul_of_nonneg_right (rare_count w hc hd) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [Size.npos w]

end Bernoulli.Profile
