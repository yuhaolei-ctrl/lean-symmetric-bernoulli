module

public import Bernoulli.ChargedRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging over all choices of the deleted coordinate
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

open Sum
open scoped Classical

noncomputable def moment (b : Bool) (q : ℕ) [NeZero q] (n l m j : ℕ) :=
  mean (value (m := m) b q n l j)

theorem moment_one (b : Bool) (q : ℕ) [NeZero q] (n l m j : ℕ) :
    1 ≤ moment b q n l m j :=
  (mean_const (Ω := Sample (Fin (m+1))) 1).symm.le.trans (mean_mono (value_one b q n l j))

theorem trace_charge (b : Bool) (q : ℕ) [NeZero q] (n l j : ℕ)
    (D : Sample (Fin (m+2))) :
    value b q n l j D ≤ ∑ i, chargeAt b q n l j (relabel (moveFirst i) D) := by
  have he (i : Fin (m+2)) : chargeAt b q n l j (relabel (moveFirst i) D) ≤
      ∑ k, chargeAt b q n l j (relabel (moveFirst k) D) :=
    single_le_sum (f := fun k => chargeAt b q n l j (relabel (moveFirst k) D))
      (fun k _ => zero_le_one.trans (charge_one _ _ _ _ _ _)) (mem_univ i)
  unfold value
  split
  next ht =>
    obtain ⟨i,hi,hj⟩ := traced_minor ht
    refine le_trans ?_ (he i)
    rw [chargeAt,ite_eq_left (show Tracked (j+1) (core (relabel (moveFirst i) D)) ∧
      (j = 0 → ¬BitSingular (core (relabel (moveFirst i) D))) from ⟨hi,hj⟩),profile_relabel]
  exact (charge_one _ _ _ _ _ _).trans (he 0)

theorem expand_mean (f : Sample (Unit ⊕ (Fin (m+1))) → ℝ) :
    mean f = mean (fun a => mean (fun C : Sample (Fin (m+1)) =>
      mean (fun x => f (border C (pack a x))))) := by
  symm
  let g := fun (a : Bool) (p : Sample (Fin (m+1)) × ((Fin (m+1)) → Bool)) => f (border p.1 (pack a p.2))
  have he := mean_equiv (exposeBorder (Fin (m+1))).symm (f := fun x => g x.1 x.2)
    (g := f) (fun _ => rfl)
  rw [mean_prod g] at he
  refine Eq.trans ?_ he
  apply congrArg mean
  funext a
  exact (mean_prod (fun C x => f (border C (pack a x)))).symm

set_option maxHeartbeats 500000 in
theorem charge_bound (w : Range n l u) (hm : m+1 ≤ n) (hn : 99*n ≤ 100*m)
    (hj : offset b ≤ j) (q : ℕ) [NeZero q] :
    mean (chargeAt (m := m) b q n l j) ≤
      moment b q n l m (j+1) * exp (2 + fee n l u (capacity n (j-1))) := by
  rw [expand_mean]
  refine le_trans (mean_mono ?_) (mean_const _).le
  intro a
  refine (mean_mono (fun C => charged_row w hj q C a)).trans ?_
  rw [mean_add,mean_mul_const,mean_const_mul,← prob_eq_mean]
  have he : exp n * prob (Unready (m := m) q n l u j) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (unready_cost q w hm hn _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  let f := fee n l u (capacity n (j-1))
  have hf : 1 ≤ exp (1+f) := one_le_exp (add_nonneg zero_le_one (fee_nonneg _ _ _ _))
  have hu := one_le_mul_of_one_le_of_one_le (moment_one b q n l m (j+1)) hf
  change moment b q n l m (j+1) * exp (1 + f) + _ ≤ moment b q n l m (j+1) * exp (2+f)
  refine (add_le_add le_rfl (he.trans hu)).trans ?_
  rw [← two_mul,show (2:ℝ)+f=1+(1+f) by ring,exp_add 1 (1+f),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 1]) (exp_pos _).le)
    (zero_le_one.trans (moment_one _ _ _ _ _ _))

end Edge

end Bernoulli.Profile
