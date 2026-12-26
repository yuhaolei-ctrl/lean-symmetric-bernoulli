module

public import Bernoulli.PathError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial moment on a principal core after a sublinear number of deletions
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter

def steps (l : ℕ) := root l ^ 12

theorem n_upper (w : Window n l u) : (n:ℝ) ≤ (2*(root l:ℝ))^20 := by
  have h : n ≤ (2 * root l)^20 := by
    rw [root,← pow_succ',← pow_mul]
    exact w.hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast h

theorem large_steps (w : Window n l u) : 100*(n:ℝ)*l ≤ (steps l:ℝ)^2 := by
  have ht := mul_le_mul (n_upper w) (Size.root_cost w)
    (by positivity) (by positivity)
  have hs := pow_le_pow_right₀ (Size.root_one w) (show (21:ℕ) ≤ 24 by decide)
  rw [steps,Nat.cast_pow,← pow_mul,show (12:ℕ)*2 = 24 from rfl]
  linarith only [ht,hs,show (0:ℝ) ≤ (root l:ℝ)^21 by positivity]

theorem triangle (w : Window n l u) (hj : steps l ≤ j) :
    20*(n:ℝ)*l ≤ ((j+1).choose 2:ℝ) := by
  have hs := (large_steps w).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) _)
  have hh : j^2 ≤ 2*((j+1).choose 2) + 1 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,add_mul,one_mul,sq]
    omega
  have ht : (j:ℝ)^2 ≤ 2*((j+1).choose 2:ℝ) + 1 := by exact_mod_cast hh
  linarith only [ht,hs,le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (Size.positive w),
    Size.npos w]

theorem stop_prob (w : Window n l u) (hm : m ≤ n) (hm' : n ≤ 2*m)
    (hj : steps l ≤ j) (hj' : j ≤ n) :
    prob (Positive (n := m) j) ≤ exp (-(n:ℝ)) := by
  refine (terminal_tail _ _).trans ?_
  have h1 : (0:ℝ) < m := by
    have ht : (n:ℝ) ≤ 2*m := by exact_mod_cast hm'
    linarith only [ht,Size.npos w]
  have h2 : (1/2:ℝ) ≤ log 2 := by simpa using log_prime_lb Nat.prime_two
  have hl : log m ≤ l :=
    (log_le_log h1 ((Nat.cast_le.mpr hm).trans (by linarith))).trans w.log_upper
  have hf : log (m.factorial:ℝ) ≤ m * (l:ℝ) := by
    have hh := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_le.mpr (Nat.factorial_le_pow m))
    rw [Nat.cast_pow,log_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have hp : (0:ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← log_le_iff_le_exp (by positivity),log_mul hp.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow,one_div,log_inv]
  linarith only [hf,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) ((j+1).choose 2)),
    triangle w hj,le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (Size.positive w),
    Size.npos w]

noncomputable def moment (q : ℕ) [NeZero q] (n l m j : ℕ) :=
  mean (fun A : Sample (Fin m) => wage n l (W (nullGroup q A) j))

theorem moment_one (q : ℕ) [NeZero q] (n l m j : ℕ) : 1 ≤ moment q n l m j :=
  (mean_const (Ω := Sample (Fin m)) 1).symm.le.trans
    (mean_mono fun _ => wage_one (W_nonneg _ _) _ _)

theorem initial_moment (q : ℕ) [NeZero q] (w : Window n l u) (s : Safe n)
    (hm : m ≤ n) (hm' : n ≤ 2*m) (hj : steps l ≤ j) (hj' : j ≤ n) :
    moment q n l m j ≤ exp 1 := by
  let Bad := fun A : Sample (Fin m) => BitSingular A ∨ Positive j A
  have hb : exp (10^22 * length n start) * prob Bad ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (room_errors w)
    exact (prob_or_le _ _).trans (add_le_add (s m hm') (stop_prob w hm hm' hj hj'))
  have he (A : Sample (Fin m)) : wage n l (W (nullGroup q A) j) ≤
      1 + exp (10^22 * length n start) * ind (Bad A) := by
    by_cases ha : Bad A
    · simp only [ha,ind,ite_true,mul_one]
      exact (wage_le _ _ _).trans (le_add_of_nonneg_left (by norm_num))
    have hh : W (nullGroup q A) j ≤ 0 :=
      not_lt.mp fun h => ha (Or.inr ⟨fun hb => ha (Or.inl hb),q,inferInstance,h⟩)
    simp [ha,wage,le_antisymm hh (W_nonneg _ _),min_eq_left (length_nonneg n start)]
  refine (mean_mono he).trans ?_
  rw [mean_add,mean_const,mean_const_mul,← prob_eq_mean]
  linarith only [hb,add_one_le_exp 1]

end Bernoulli.Profile
