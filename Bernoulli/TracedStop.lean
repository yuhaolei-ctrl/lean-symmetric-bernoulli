module

public import Bernoulli.EdgeBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping the moment recursion with a large torsion index
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

theorem stop_prob (w : Window n l u) (hm : m ≤ n) (hm' : n ≤ 2*m)
    (hj : steps l ≤ j) (hj' : j ≤ n) :
    prob (Positive (n := m) j) ≤ exp (-6*(n:ℝ)) := by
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


theorem traced_stop (w : Range n l u) (hm : m+1 ≤ n) (hn : n ≤ 2*m)
    (hj : steps l ≤ j) (hj' : j+1 ≤ n) (q : ℕ) [NeZero q] :
    prob (fun C : Sample (Fin (m+1)) => Tracked j C ∧ 0 < W (nullGroup q C) (j+1)) ≤
      exp (-5*n) := by
  have h1 := stop_prob w.window hm (by omega) (hj.trans (Nat.le_succ _)) hj'
  have h2 := prob_union_le univ (fun i C => Positive j (minorAt i C)) _
    (fun i _ => (minor_prob i (Positive j)).le.trans
      (stop_prob w.window (Nat.le_of_succ_le hm) hn hj (by omega)))
  rw [card_univ,Fintype.card_fin] at h2
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · rintro C ⟨⟨i,hi⟩|⟨_,hc⟩,hh⟩
    · exact Or.inr ⟨i,mem_univ _,hi,q,inferInstance,hh.trans_le (minor_W q i C j)⟩
    · exact Or.inl ⟨hc,q,inferInstance,hh⟩
  rw [← one_add_mul,show -5*(n:ℝ) = n + -6*(n:ℝ) by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact le_trans (by rw [add_comm]; exact add_le_add_left (Nat.cast_le.mpr hm) _) (add_one_le_exp _)

theorem initial_moment (w : Range n l u) (hm : m+1 ≤ n) (hn : n ≤ 2*m)
    (hj : steps l ≤ j) (hj' : j+1 ≤ n) (b : Bool) (q : ℕ) [NeZero q] :
    moment b q n l m j ≤ exp 1 := by
  let P := fun C : Sample (Fin (m+1)) => Tracked j C ∧ 0 < W (nullGroup q C) (j+1)
  have he (C : Sample (Fin (m+1))) : value b q n l j C ≤ 1 + exp n * ind (P C) := by
    unfold value
    split
    next ht =>
      by_cases hp : P C
      · rw [ind_of_true hp,mul_one]
        exact le_add_of_nonneg_of_le zero_le_one (pay_top _ _ _ _)
      have hz := le_of_not_gt (fun h => hp ⟨ht,h⟩)
      refine le_add_of_le_of_nonneg (exp_le_one_iff.mpr ?_) (mul_nonneg (exp_pos _).le
        (ind_nonneg _))
      exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg hz (by positivity)))
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (ind_nonneg _))
  refine (mean_mono he).trans ?_
  rw [mean_add,mean_const,mean_const_mul,← prob_eq_mean]
  have hh : exp n * prob P ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (traced_stop w hm hn hj hj' q) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  linarith only [hh,add_one_le_exp 1]

end Edge

end Bernoulli.Profile
