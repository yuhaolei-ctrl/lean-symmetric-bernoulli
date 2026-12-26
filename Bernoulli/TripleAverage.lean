module

public import Bernoulli.SelectPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converting many qualified triples to a probability bound
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}
open Bernoulli.Frame Exchange
set_option exponentiation.threshold 3000
open Plane
variable {K : ℝ}
open scoped Topology
variable {c : ℝ}
variable {A : Sample (Pos n)} {i j k : Pos n} {P : Sample (Pos n) → Prop}

theorem mean_score (n : ℕ) (K : ℝ) :
    mean (score (n := n) K) = ((n:ℝ)+3)^3 * prob (Ready (n := n) K) := by
  have h (k i j : Pos n) :
      mean (fun A => ind (Works K A k i j)) = prob (Ready (n := n) K) := by
    rw [← prob_eq_mean]
    exact ready_relabel _ _
  unfold score
  rw [mean_sum (fun k A => ∑ i, ∑ j, ind (Works K A k i j))]
  simp_rw [fun k => mean_sum (fun i A => ∑ j, ind (Works K A k i j)),
    fun k i => mean_sum (fun j A => ind (Works K A k i j)),h]
  simp only [sum_const,card_univ,nsmul_eq_mul,Pos,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem triple_average (hc : 0 < c)
    (h : ∀ A, P A → c * ((n:ℝ)+3)^3 ≤ score K A) :
    prob P ≤ prob (Ready (n := n) K) / c := by
  have he : c * ((n:ℝ)+3)^3 * prob P ≤ mean (score (n := n) K) := by
    rw [prob_eq_mean,← mean_const_mul]
    apply mean_mono
    intro A
    by_cases hf : P A
    · rw [ind_of_true hf,mul_one]; exact h A hf
    rw [ind_of_false hf,mul_zero]
    exact score_nonneg _ _
  rw [mean_score,mul_comm c,mul_assoc,mul_comm c] at he
  exact (le_div_iff₀ hc).mpr (le_of_mul_le_mul_left he (by positivity))

def Spoiled (E : Sample (Fin (n+2)) → Prop) (A : Sample (Pos n)) :=
  ∃ k : Pos n, Fault E (relabel (moveFirst k) A)

theorem spoiled_cost :
    ∀ᶠ n in atTop, ∀ E : Sample (Fin (n+2)) → Prop, prob E ≤ cutoff (n+2) →
      prob (Spoiled (n := n) E) ≤ ((n:ℝ)+3) * (1/2:ℝ)^(n+3) := by
  filter_upwards [(tendsto_add_atTop_nat 2).eventually rare_fault] with n hr E he
  have hb := (hr E he).trans (mul_le_of_le_one_right (by positivity) (tariff_le _))
  have hm : (Fintype.card (Pos n):ℝ) = n+3 := by simp [Pos]
  rw [← hm]
  refine union_total _ (fun k A => Fault E (relabel (moveFirst k) A)) (fun _ h => h) ?_
  intro k
  rw [prob_equiv (relabel (moveFirst k)) (Q := Fault E) (fun _ => Iff.rfl)]
  exact hb

end Bernoulli.Transfer
