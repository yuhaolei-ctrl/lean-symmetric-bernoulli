module

public import Bernoulli.Thin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds on a narrow arc of the prime field

Iterated doubling bounds the number of frequencies with multiplier
extremely close to one. All thresholds are independent of the prime.
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod Filter Topology
open scoped Pointwise

variable {q : ℕ} [Fact q.Prime]

noncomputable def arc (q : ℕ) [Fact q.Prime] (k : ℕ) : Finset (ZMod q) :=
  univ.filter fun t => (1 - fast t) * 4^k ≤ 1/32

@[simp] theorem mem_arc {x : ZMod q} {k : ℕ} :
    x ∈ arc q k ↔ (1 - fast x) * 4^k ≤ 1/32 := by simp [arc]

theorem arc_nonempty (k : ℕ) : (arc q k).Nonempty := by
  refine ⟨0,?_⟩
  simp [fast,multiplier]

theorem arc_preferred (k : ℕ) : arc q k ⊆ preferred q := by
  intro x hx
  rw [mem_arc] at hx
  have ht := (le_mul_of_one_le_right (sub_nonneg.mpr (fast_range x).2)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := k))).trans hx
  rw [mem_preferred]
  unfold fast multiplier at ht
  linarith

theorem arc_double (k : ℕ) : arc q (k+1) + arc q (k+1) ⊆ arc q k := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  rw [mem_arc,pow_succ] at hx hy
  have e := mul_le_mul_of_nonneg_right (char_add_bound x y) (show (0:ℝ) ≤ 4^k by positivity)
  rw [mem_arc]
  unfold fast multiplier at hx hy ⊢
  linarith only [e,hx,hy]

theorem arc_small (k : ℕ) : 2^k * (#(arc q k) - 1) ≤ q := by
  induction k with
  | zero =>
    have he := card_le_univ (arc q 0)
    rw [ZMod.card] at he
    omega
  | succ k ih =>
    have hq := (Fact.out : q.Prime).one_lt
    have hg := ZMod.cauchy_davenport (Fact.out : q.Prime) (arc_nonempty (q := q) (k+1))
      (arc_nonempty (k+1))
    have h := hg.trans (card_le_card (arc_double k))
    have he := card_le_card (arc_preferred (q := q) k)
    have hp := preferred_small (Fact.out : q.Prime)
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega : 2 * (#(arc q (k+1)) - 1) ≤ #(arc q k) - 1)).trans ih

theorem arc_sixteen (hq : 65536 ≤ q) : (#(arc q 16):ℝ) ≤ (q:ℝ)/16384 := by
  have h := arc_small (q := q) 16
  norm_num at h
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (by omega : #(arc q 16) * 16384 ≤ q)

noncomputable def decay : ℝ := 1 - 1/137438953472

theorem smoothing_exists : ∃ k : ℕ, 0 < k ∧ decay^k ≤ 1/16384 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [decay] : 0 ≤ decay) (by norm_num [decay] : decay < 1)
  exact (eventually_gt_atTop 0 |>.and
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16384)))).exists

noncomputable def smoothPower : ℕ := Classical.choose smoothing_exists

theorem smoothPower_pos : 0 < smoothPower := (Classical.choose_spec smoothing_exists).1

theorem fast_smooth (hq : 65536 ≤ q) :
    ∑ x : ZMod q, fast x ^ smoothPower ≤ (q:ℝ)/8192 := by
  have hb (x : ZMod q) : fast x ^ smoothPower ≤ ind (x ∈ arc q 16) + 1/16384 := by
    by_cases h : x ∈ arc q 16
    · rw [ind_of_true h]
      exact (pow_le_one₀ (fast_range x).1 (fast_range x).2).trans (by norm_num)
    rw [ind_of_false h,zero_add]
    rw [mem_arc,not_le] at h
    norm_num at h
    have he : fast x ≤ decay := by unfold decay; linarith
    exact (pow_le_pow_left₀ (fast_range x).1 he _).trans (Classical.choose_spec smoothing_exists).2
  refine (sum_le_sum (fun i _ => hb i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have he : ∑ x : ZMod q, ind (x ∈ arc q 16) = (#(arc q 16) : ℝ) := by
    simp [ind,arc]
  rw [he]
  linarith only [arc_sixteen hq]

end Bernoulli
