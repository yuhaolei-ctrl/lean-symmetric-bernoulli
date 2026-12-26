module

public import Bernoulli.EdgeEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging large pivot jumps separately from the ordinary row cost
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

noncomputable def pay (b : Bool) (n l : ℕ) (z : ℝ) :=
  exp (min ((boost:ℝ)*(z / (2*l))) (ceiling b*n))

theorem pay_one {z : ℝ} (hz : 0 ≤ z) (b : Bool) (n l : ℕ) : 1 ≤ pay b n l z := by
  have h : 0 ≤ ceiling b := by linarith only [(ceiling_bounds b).1]
  exact one_le_exp (le_min (by positivity) (by positivity))

theorem pay_top (b : Bool) (n l : ℕ) (z : ℝ) : pay b n l z ≤ exp (n:ℝ) := by
  exact exp_le_exp.mpr ((min_le_right _ _).trans
    (mul_le_of_le_one_left (by positivity) (ceiling_bounds _).2))

theorem pay_small {z z' : ℝ} (hw : z' ≤ z + 2 * log k) (hs : log k/l ≤ length n boost) :
    pay b n l z' ≤ pay b n l z * exp ((boost:ℝ)*min (log k/l) (length n boost)) := by
  rw [pay,pay,← exp_add,exp_le_exp,min_eq_left hs]
  have hh : 0 ≤ log k/l := div_nonneg (log_natCast_nonneg _) (by positivity)
  have hu : z'/(2*l) ≤ z/(2*l) + log k/l := by
    refine (div_le_div_of_nonneg_right hw (by positivity)).trans_eq ?_
    rw [add_div,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rcases le_total (ceiling b*n) (boost*(z/(2*(l:ℝ)))) with he|he
  · rw [min_eq_right he]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left he,← mul_add]
  exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))

theorem pay_step (w : Range n l u) {x : Fin m → Bool} {z z' : ℝ}
    (hk : k ∣ addOrderOf v) (hh : Hit v k x) (hw : z' ≤ z + 2 * log k)
    (hc : b = true → log (addOrderOf v) ≤ (l:ℝ) * length n boost) :
    pay b n l z' ≤ pay b n l z * rowCost n l v x +
      exp (0.63*n) * ind (BigHit v ((l:ℝ)*length n boost) x) := by
  have hl : (0:ℝ) < l := by linarith only [Size.positive w.window]
  by_cases hs : log k/l ≤ length n boost
  · exact ((pay_small hw hs).trans (mul_le_mul_of_nonneg_left (row_le w hk hh)
      (exp_pos _).le)).trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (ind_nonneg _)))
  have ht := (lt_div_iff₀ hl).mp (not_le.mp hs)
  have he : b = false := by
    cases b
    · rfl
    have hp := addOrderOf_pos v
    have hu := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hk hp))
      (Nat.cast_le.mpr (Nat.le_of_dvd hp hk))
    linarith only [hu,ht,hc rfl]
  have hb : BigHit v ((l:ℝ)*length n boost) x :=
    ⟨k,hk,by linarith only [ht,log_natCast_nonneg k],hh⟩
  rw [ind_of_true hb,mul_one,he]
  refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le ?_) (exp_le_exp.mpr (min_le_right _ _))
  exact (exp_pos _).le.trans (row_le w hk hh)

theorem capacity_cut (hj : high ≤ j) :
    capacity n (j-1) ≤ length n boost := by
  unfold high at hj
  have ht : boost^16 ≤ max 1 (j-1) := by omega
  rw [capacity,length]
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (Nat.cast_pos.mpr boost_pos) _) (by exact_mod_cast ht)

theorem fee_nonneg (n l u j : ℕ) : 0 ≤ fee n l u (capacity n j) := by
  have := length_nonneg n (root l)
  have := capacity_nonneg n j
  unfold fee
  positivity

theorem pay_mean (w : Range n l u) (hj : offset b ≤ j)
    (h : Control n l u (capacity n (j-1)) v) {z : ℝ} (hz : 0 ≤ z) (f : (Fin m → Bool) → ℝ)
    (hs : ∀ x, ∃ k, k ∣ addOrderOf v ∧ Hit v k x ∧ f x ≤ z + 2*log k) :
    mean (fun x => pay b n l (f x)) ≤
      pay b n l z * exp (1 + fee n l u (capacity n (j-1))) := by
  have hc : b = true → log (addOrderOf v) ≤ (l:ℝ) * length n boost := by
    rintro rfl
    rw [mul_comm]
    exact h.size.trans (mul_le_mul_of_nonneg_right (capacity_cut hj) (Nat.cast_nonneg _))
  have he (x) : pay b n l (f x) ≤ pay b n l z * rowCost n l v x +
      exp (0.63*n) * ind (BigHit v ((l:ℝ)*length n boost) x) := by
    obtain ⟨k,hk,hh,hw⟩ := hs x
    exact pay_step w hk hh hw hc
  refine (mean_mono he).trans ?_
  rw [mean_add,mean_const_mul,mean_const_mul,← prob_eq_mean]
  have ht : exp (0.63*n)*prob (BigHit v ((l:ℝ)*length n boost)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h.rare (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hu := one_le_mul_of_one_le_of_one_le (pay_one hz b n l)
    (one_le_exp (fee_nonneg n l u (j-1)))
  refine (add_le_add (mul_le_mul_of_nonneg_left (row_mean w h (capacity_nonneg _ _))
    (exp_pos _).le) (ht.trans hu)).trans ?_
  unfold pay
  rw [exp_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le

end Edge

end Bernoulli.Profile
