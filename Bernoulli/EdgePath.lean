module

public import Bernoulli.EdgeMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of tracing a chain of invertible and corank-one minors
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

theorem advance (w : Range n l u) (hm : m+2 ≤ n) (hn : 99*n ≤ 100*m)
    (hj : offset b ≤ j) (q : ℕ) [NeZero q] :
    moment b q n l (m+1) j ≤ moment b q n l m (j+1) *
      exp ((l:ℝ) + (2+fee n l u (capacity n (j-1)))) := by
  refine (mean_mono (trace_charge (m := m) b q n l j)).trans ?_
  let f := fun (i : Fin (m+2)) D => chargeAt b q n l j (relabel (moveFirst i) D)
  have he (i : Fin (m+2)) (_ : i ∈ univ) :
      mean (f i) ≤ moment b q n l m (j+1)*exp (2 + fee n l u (capacity n (j-1))) := by
    have hu : mean (f i) = mean (chargeAt (m := m) b q n l j) :=
      mean_equiv (relabel (moveFirst i)) fun _ => rfl
    exact hu.le.trans (charge_bound w (by omega) hn hj q)
  rw [mean_sum f]
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,exp_add (l:ℝ),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (moment_one _ _ _ _ _ _))
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity)).mp (w.near_size hm (by omega))

noncomputable def fund (n l u j : ℕ) : ℝ :=
  j * (4*l + 2*boost * length n (root l)) +
    600*n*exp (-(10*(u:ℝ))) * log ((j:ℝ)+1)

theorem capacity_double (j n i : ℕ) : capacity n (i+j-1) ≤ 2*capacity n j := by
  have he : ((max 1 j:ℕ):ℝ) ≤ 2*(max 1 (i+j-1):ℕ) := by
    exact_mod_cast (show max 1 j ≤ 2*max 1 (i+j-1) by omega)
  rw [capacity,capacity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

theorem charge (w : Range n l u) (j i : ℕ) :
    (l:ℝ) + (2 + fee n l u (capacity n (i+j-1))) + fund n l u j ≤ fund n l u (j+1) := by
  rw [fee,fund,fund,Nat.cast_add,Nat.cast_one]
  have hh := (capacity_double j n i).trans
    (mul_le_mul_of_nonneg_left (capacity_charge j n) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hh (exp_pos (-(10*(u:ℝ)))).le,Size.positive w.window]

theorem moment_path (q : ℕ) [NeZero q] (w : Range n l u) (b : Bool)
    (h : m+j+1 = n) (hn : 99*n ≤ 100*m) :
    moment b q n l (n-1) (offset b) ≤
      moment b q n l m (offset b+j) * exp (fund n l u j) := by
  induction j generalizing m with
  | zero =>
    have he : n-1 = m := by omega
    simp [he,fund]
  | succ j ih =>
    refine (ih (m := m+1) (by omega) (by omega)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (advance w (by omega : m+2 ≤ n) hn (Nat.le_add_right (offset b) j) q)
      (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (charge w _ _))
      (zero_le_one.trans (moment_one _ _ _ _ _ _))

end Edge

end Bernoulli.Profile
