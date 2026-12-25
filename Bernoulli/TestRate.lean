module

public import Bernoulli.TestBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for all sampled labels with the two row tests
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

noncomputable def testBound (t : ℝ) := min 1 (exp (4-t))

theorem test_range (t : ℝ) : testBound t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (exp_pos _).le,min_le_left _ _⟩

theorem test_pow (t : ℝ) (k : ℕ) :
    testBound t ^ k ≤ exp (k*(4-t)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (test_range t).1 (min_le_right _ _) _

theorem test_cost {n d h k u l a f : ℕ} {s g t : ℝ} (p : Budget n d h s g)
    (hk : (k:ℝ) ≤ 16*d*s) (hu : 4*d*u ≤ 5*n) (hl : 8*l ≤ 5*n)
    (ha : n ≤ a+k+u+l) (he : n ≤ a+f+2*k+u) (he' : a+f ≤ n)
    (ht : t ∈ Set.Icc (0:ℝ) s) :
    recordCost n h ^ 2 * (testBound (t+g)^a * testBound t^f) ≤
      (exp (-(t+1))/2)^n * exp (-(n*g/16)) := by
  have h0 : exp (-(t+2)) ≤ exp (-(t+1))/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left
      (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  refine (mul_le_mul p.record (mul_le_mul (test_pow _ _) (test_pow _ _)
    (pow_nonneg (test_range _).1 _) (exp_pos _).le)
    (mul_nonneg (pow_nonneg (test_range _).1 _) (pow_nonneg (test_range _).1 _))
    (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h0 n)
    (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [p.rate hk hu hl ha he he' ht]

variable {D : Type} [Fintype D] [DecidableEq D]
variable [DecidableEq I] {d : ℕ} [NeZero d]
variable {g s t : ℝ} {S U L : Finset I}

theorem fits_rate (p : Budget (Fintype.card I) d (Fintype.card D) s g)
    (hk : (#S:ℝ) ≤ 16*d*s) (hu : 4*d* #U ≤ 5*Fintype.card I)
    (hl : 8* #L ≤ 5*Fintype.card I) (ht : t ∈ Set.Icc (0:ℝ) s) :
    prob (Fits S U L (testBound t) (testBound (t+g)) (exp (-(t+1))) (8*d) q D) ≤
      exp (-(Fintype.card I*g/16)) := by
  apply le_of_mul_le_mul_left _ (pow_pos (half_pos (exp_pos (-(t+1)))) (Fintype.card I))
  refine (fits_bound (exp_pos _).le (test_range _) (test_range _)).trans
    (test_cost p hk hu hl ?_ ?_ ?_ ht)
  all_goals
    rw [card_compl]
    have := card_union_le U L
    have := card_le_univ (U ∪ L)
    have hg : #(L \ U) + #U = #(U ∪ L) := by
      rw [← card_union_of_disjoint sdiff_disjoint,sdiff_union_self_eq_union,union_comm]
    omega

end Bernoulli.Spectrum
