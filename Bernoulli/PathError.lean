module

public import Bernoulli.ProfileMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The error incurred by rejected principal minors
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter

def Safe (n : ℕ) :=
  ∀ m : ℕ, n ≤ 2*m → prob (BitSingular (ι := Fin m)) ≤ exp (-(n:ℝ)/10^15)

theorem safe_eventual : ∀ᶠ n : ℕ in atTop, Safe n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp singular_exponential
  filter_upwards [eventually_ge_atTop (2*N+10^15)] with n hn m hm
  let k := (m+1)/2199023255552
  have hh : (n:ℝ) ≤ 10^14 * (k:ℝ) := by
    exact_mod_cast (show n ≤ 10^14 * k by unfold k; omega)
  rw [← singular_bit_prob]
  refine (hN (m+1) (by omega)).trans ?_
  change (1/2:ℝ)^k ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  have h2 : (1/2:ℝ) ≤ log 2 := by simpa using log_prime_lb Nat.prime_two
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) k]

theorem cost_ceiling (n : ℕ) : 10^22 * length n start ≤ (n:ℝ)/10^20 := by
  have ht : (10^20:ℝ) = start := by exact_mod_cast (show 10^20 = start from rfl)
  have h1 : (10^42:ℝ) ≤ (start:ℝ)^16 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by rw [← ht]; norm_num) (show (3:ℕ) ≤ 16 by decide))
    rw [← ht]
    norm_num
  have hp := start_pos
  rw [length,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem big_n (w : Window n l u) : (10^30:ℝ) ≤ n :=
  (Size.root_floor w).trans ((le_self_pow₀ (Size.root_one w) (by decide : (19:ℕ) ≠ 0)).trans
    (Size.root_low w))

theorem room_errors (w : Window n l u) :
    exp (10^22 * length n start) * (exp (-(n:ℝ)/10^15) + exp (-(n:ℝ))) ≤ 1 := by
  have hh : exp (-(n:ℝ)) ≤ exp (-(n:ℝ)/10^15) :=
    exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have ht : exp (-(n:ℝ)/10^15) + exp (-(n:ℝ)) ≤ exp 1 * exp (-(n:ℝ)/10^15) := by
    linarith only [hh,mul_le_mul_of_nonneg_right h2 (exp_pos (-(n:ℝ)/10^15)).le]
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_one_iff]
  linarith only [cost_ceiling n,big_n w]

theorem reject_all (q : ℕ) [NeZero q] (w : Window n l u) (hm : m ≤ n) (hm' : n ≤ 2*m) :
    prob (fun A : Sample (Fin m) => ∃ t ∈ Icc start (root l), Reject q n l u t A) ≤
      exp (-(n:ℝ)) := by
  have ht (t : ℕ) (hi : t ∈ Icc start (root l)) :=
    reject_cost q (show Band n l u t from ⟨w,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩) hm hm'
  have hs : root l ≤ n := Nat.le_trans
    (Nat.le_self_pow (by decide : (19:ℕ) ≠ 0) _) (by exact_mod_cast Size.root_low w)
  refine (prob_union_le _ _ _ ht).trans ?_
  rw [Nat.card_Icc]
  have hu : ((root l + 1 - start:ℕ):ℝ) ≤ exp n := by
    refine le_trans ?_ (add_one_le_exp _)
    exact_mod_cast (show root l + 1 - start ≤ n + 1 by omega)
  refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem accept_error (q : ℕ) [NeZero q] (w : Window n l u) (s : Safe n)
    (hm : m ≤ n) (hm' : n ≤ 2*m) :
    exp (10^22 * length n start) *
      prob (fun A : Sample (Fin m) => ¬ Accepted q n l u A) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (room_errors w)
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans
    (add_le_add (s m hm') (reject_all q w hm hm')))
  intro A ha
  exact or_iff_not_imp_left.mpr fun h => by
    by_contra! hh
    exact ha ⟨h,hh⟩

end Bernoulli.Profile
