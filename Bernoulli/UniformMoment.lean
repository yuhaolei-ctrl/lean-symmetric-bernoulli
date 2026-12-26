module

public import Bernoulli.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first noncyclic profile has a small truncated exponential moment
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter

theorem local_cost (w : Window n l u) :
    (1+(steps l:ℝ)*(1 + 10^23 * length n (root l))) * ((2:ℝ)^u)^3 ≤ (n:ℝ)/2 := by
  have h : Band n l u (root l) := ⟨w,start_le w,le_rfl⟩
  have hx : 1 ≤ length n (root l) := by linarith only [h.long,Size.positive w]
  have hx0 := length_nonneg n (root l)
  have hs : 1 ≤ (steps l:ℝ) := by
    rw [steps,Nat.cast_pow]
    exact one_le_pow₀ h.one
  have ht : ((2:ℝ)^u)^3 ≤ root l :=
    (pow_le_pow_right₀ w.one (show (3:ℕ) ≤ 200 by decide)).trans (Size.root_big w)
  have hu : 1+(steps l:ℝ)*(1+10^23*length n (root l)) ≤
      10^24 * (steps l:ℝ) * length n (root l) := by
    linarith only [hs,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (steps l))]
  refine (mul_le_mul hu ht (by positivity) (by positivity)).trans ?_
  have hp : (2*10^24:ℝ) ≤ (root l:ℝ)^3 := by
    linarith only [Size.root_floor w,le_self_pow₀ h.one (by decide : (3:ℕ) ≠ 0)]
  rw [steps,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity :
    0 ≤ (root l:ℝ)^13 * length n (root l)),product_length h.pos n]

noncomputable def allowance (n u : ℕ) := (n:ℝ) / ((2:ℝ)^u)^3

theorem total_cost (w : Window n l u) : 1 + fund n l u (steps l) ≤ allowance n u := by
  rw [fund,allowance,le_div_iff₀ (by positivity)]
  linarith only [local_cost w,harmonic_cost w]

theorem uniform_moment (q : ℕ) [NeZero q] (w : Window n l u) (s : Safe n) :
    moment q n l n 1 ≤ exp (allowance n u) := by
  have hs : 2*steps l ≤ n := Size.path_short w
  have hp : 0 < steps l := pow_pos (start_pos.trans_le (start_le w)) _
  let m := n - steps l
  have hh : m + steps l = n := by unfold m; omega
  refine (moment_path q w s hh (by omega)).trans ?_
  have h := initial_moment q w s (m := m) (j := steps l+1)
    (by omega) (by omega) (by omega) (by omega)
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (total_cost w)

theorem profile_tail (q : ℕ) [NeZero q] (w : Window n l u) (s : Safe n)
    {z : ℝ} (hz : z ≤ length n start) :
    prob (fun A : Sample (Fin n) => 2 * (l:ℝ) * z ≤ W (nullGroup q A) 1) ≤
      exp (allowance n u - 10^22*z) := by
  let P := fun A : Sample (Fin n) => 2 * (l:ℝ) * z ≤ W (nullGroup q A) 1
  have hl : (0:ℝ) < l := by linarith only [Size.positive w]
  have ht (A : Sample (Fin n)) : ind (P A) * exp (10^22*z) ≤
      wage n l (W (nullGroup q A) 1) := by
    by_cases h : P A
    · rw [show ind (P A) = 1 by simp [h],one_mul,wage,exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_min ((le_div_iff₀' (by positivity : 0 < 2*(l:ℝ))).mpr h) hz
    · rw [show ind (P A) = 0 by simp [h],zero_mul]
      exact (wage_pos _ _ _).le
  have hh := (mean_mono ht).trans (uniform_moment q w s)
  rw [mean_mul_const,← prob_eq_mean] at hh
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  exact hh

end Bernoulli.Profile
