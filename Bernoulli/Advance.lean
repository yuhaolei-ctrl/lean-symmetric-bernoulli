module

public import Bernoulli.StartMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursion without conditioning the law of the earlier minors
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter

theorem moment_expand (q : ℕ) [NeZero q] (n l m j : ℕ) :
    moment q n l (m+1) j = mean (fun (b : Bool) => mean (fun A : Sample (Fin m) =>
      mean (fun x => wage n l (W (nullGroup q (border A (pack b x))) j)))) := by
  let f := fun A : Sample (Unit ⊕ Fin m) => wage n l (W (nullGroup q A) j)
  have h : moment q n l (m+1) j = mean f := by
    apply mean_equiv (relabel (firstEquiv m))
    intro A
    unfold f
    rw [profile_relabel]
  rw [h]
  symm
  let g := fun (b : Bool) (p : Sample (Fin m) × (Fin m → Bool)) =>
    f (border p.1 (pack b p.2))
  have he := mean_equiv (exposeBorder (Fin m)).symm (f := fun x => g x.1 x.2)
    (g := f) (fun _ => rfl)
  rw [mean_prod g] at he
  refine Eq.trans ?_ he
  apply congrArg mean
  funext b
  exact (mean_prod (fun A x => f (border A (pack b x)))).symm

theorem fee_nonneg (n l u j : ℕ) : 0 ≤ fee n l u (capacity n j) := by
  have := length_nonneg n (root l)
  have := capacity_nonneg n j
  unfold fee
  positivity

theorem moment_step (q : ℕ) [NeZero q] (w : Window n l u) (s : Safe n)
    (hm : m ≤ n) (hm' : n ≤ 2*m) (j : ℕ) :
    moment q n l (m+1) (j+1) ≤
      moment q n l m (j+2) * exp (1 + fee n l u (capacity n j)) := by
  let c := exp (10^22 * length n start)
  let f := fee n l u (capacity n j)
  let g := fun A : Sample (Fin m) => wage n l (W (nullGroup q A) (j+2))
  let Bad := fun A : Sample (Fin m) => ¬Accepted q n l u A
  rw [moment_expand]
  refine le_trans (mean_mono ?_) (mean_const _).le
  intro b
  have ht (A : Sample (Fin m)) :
      mean (fun x => wage n l (W (nullGroup q (border A (pack b x))) (j+1))) ≤
        g A * exp f + c * ind (Bad A) := by
    by_cases ha : Accepted q n l u A
    · exact (accepted_moment w hm ha j b).trans (le_add_of_nonneg_right
        (mul_nonneg (exp_pos _).le (ind_nonneg _)))
    · have he : ind (Bad A) = 1 := by simp [Bad,ha]
      rw [he,mul_one]
      refine le_add_of_nonneg_of_le (mul_nonneg (wage_pos _ _ _).le (exp_pos _).le) ?_
      exact (mean_mono fun _ => wage_le _ _ _).trans (mean_const _).le
  refine (mean_mono ht).trans ?_
  rw [mean_add,mean_mul_const,mean_const_mul,← prob_eq_mean]
  change moment q n l m (j+2) * exp f + c * prob Bad ≤
    moment q n l m (j+2) * exp (1+f)
  have hb : c * prob Bad ≤ 1 := accept_error q w s hm hm'
  have hf : 1 ≤ exp f := one_le_exp (fee_nonneg _ _ _ _)
  have he := one_le_mul_of_one_le_of_one_le (moment_one q n l m (j+2)) hf
  have hp : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  rw [exp_add]
  linarith only [hb,he,mul_le_mul_of_nonneg_right hp (show 0 ≤ moment q n l m (j+2) * exp f by
    linarith only [he])]

end Bernoulli.Profile
