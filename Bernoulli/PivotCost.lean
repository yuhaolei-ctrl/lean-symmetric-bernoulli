module

public import Bernoulli.LazyColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds by the cost of the pivot coordinates

All omitted factors belong to [0,1]. Averaging the remaining coordinate
factors gives the probability of a zero step to the power of the codimension.
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod

variable {q d : ℕ} [NeZero q] [NeZero d] {ι : Type} [Fintype ι]

theorem mean_pi_mul [DecidableEq ι] {Ω : Type} [Fintype Ω] (f : ι → Ω → ℝ) :
    mean (fun x : ι → Ω => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  simp only [mean,Nat.card_pi,Nat.cast_prod,prod_div_distrib]
  rw [Fintype.prod_sum]

theorem multiplier_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (x : ZMod q) :
    0 ≤ multiplier p x ∧ multiplier p x ≤ 1 := by
  unfold multiplier
  have hx := char_bounds x
  constructor <;> nlinarith only [hp,hp',hx.1,hx.2]

variable [Fact q.Prime]

theorem mean_multiplier (p : ℝ) :
    mean (multiplier (q := q) p) = 1-p := by
  have hzero : ∑ x : ZMod q, (stdAddChar x).re = 0 := by
    have h := AddChar.sum_mulShift (1 : ZMod q) (isPrimitive_stdAddChar q)
    rw [← Complex.re_sum]
    simpa using congrArg Complex.re h
  have hn : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [mean,multiplier,sum_sub_distrib,← mul_sum,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,hzero,mul_one,sub_zero,Nat.card_eq_fintype_card]
  exact (div_eq_iff hn).mpr (by ring)

theorem lazyProb_pivot [DecidableEq ι] (hd : 2 ≤ d) (V : Submodule (ZMod q) (ι → ZMod q)) :
    lazyProb d V ≤ (1-1/(d:ℝ))^codim V := by
  obtain ⟨Q⟩ := chart_exists V
  let f := multiplier (q := q) (1/(d:ℝ))
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 :=
    multiplier_bounds (by positivity) (one_div_le_one_div_of_le
      (by norm_num) (by exact_mod_cast hd)) x
  have hm := mean_pi_mul (fun _ : Fin (codim V) => f)
  simp only [f,mean_multiplier,prod_const,card_univ,Fintype.card_fin] at hm
  rw [lazyProb_formula Q,← hm]
  apply mean_mono
  intro v
  have ht := prod_le_prod_of_subset_of_le_one₀
    (f := fun i => f (Q.dual v i)) (subset_univ (univ.map Q.pos))
    (fun _ _ => (hf _).1) (fun _ _ _ => (hf _).2)
  rw [prod_map] at ht
  refine ht.trans_eq (prod_congr rfl ?_)
  intro j _
  exact congrArg f (congrFun (Q.dual_pos v) j)

theorem slow_pivot [DecidableEq ι] (V : Submodule (ZMod q) (ι → ZMod q)) :
    lazyProb 64 V ≤ (63/64:ℝ)^codim V := by
  simpa only [Nat.cast_ofNat,show (1-1/64:ℝ) = 63/64 by norm_num] using lazyProb_pivot (by decide : 2 ≤ 64) V

end Bernoulli
