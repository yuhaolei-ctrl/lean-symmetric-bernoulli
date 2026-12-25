module

public import Bernoulli.Thin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds on a narrow arc in a cyclic group

Iterated doubling bounds the number of frequencies with multiplier
extremely close to one. All thresholds are independent of the modulus.
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod Filter Topology
open scoped Pointwise

variable {q : ℕ} [NeZero q]

noncomputable def arc (q : ℕ) [NeZero q] (k : ℕ) : Finset (ZMod q) :=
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

theorem arc_sub (k : ℕ) : arc q (k+1) - arc q (k+1) ⊆ arc q k := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
  rw [mem_arc,pow_succ] at hx hy
  have e := mul_le_mul_of_nonneg_right (char_add_bound x (-y)) (show (0:ℝ) ≤ 4^k by positivity)
  rw [← sub_eq_add_neg,char_neg_conj,Complex.conj_re] at e
  rw [mem_arc]
  unfold fast multiplier at hx hy ⊢
  linarith only [e,hx,hy]

theorem preferred_closed {D : Finset (ZMod q)} (hd : D ⊆ preferred q)
    (hc : ∀ x ∈ D, ∀ y ∈ D, x-y ∈ D) {x : ZMod q} (hx : x ∈ D) : x = 0 := by
  by_contra h
  have hl (r : ZMod q) : 3/4 ≤ (stdAddChar (r*x)).re := by
    have he := contains_multiples hc hx r.val
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val] at he
    exact (mem_preferred.mp (hd he)).le
  have he := mean_mono hl
  rw [mean_const,← cmean_re (fun r => stdAddChar (r*x)),char_mean,Complex.ofReal_re,
    ind_of_false h] at he
  norm_num at he

theorem arc_small (k : ℕ) :
    #(arc q k) ≤ 1 ∨ (3/2:ℝ)^k * #(arc q k) ≤ q := by
  induction k with
  | zero =>
    have he := card_le_univ (arc q 0)
    rw [ZMod.card] at he
    right
    rw [pow_zero,one_mul]
    exact_mod_cast he
  | succ k ih =>
    have hz : (0:ZMod q) ∈ arc q (k+1) := by simp [fast,multiplier]
    have hs := subset_sub_self hz
    have hu := arc_sub (q := q) k
    rcases ih with h|h
    · exact Or.inl ((card_le_card (hs.trans hu)).trans h)
    by_cases hg : 2 * #(arc q (k+1) - arc q (k+1)) < 3 * #(arc q (k+1))
    · have h0 (x) (hx : x ∈ arc q (k+1)) : x = 0 :=
        preferred_closed (hu.trans (arc_preferred k)) (fun _ ha _ hb => sub_closed hg ha hb) (hs hx)
      exact Or.inl (card_le_one.mpr fun x hx y hy => (h0 _ hx).trans (h0 _ hy).symm)
    right
    have hh : 3 * #(arc q (k+1)) ≤ 2 * #(arc q k) :=
      (not_lt.mp hg).trans (Nat.mul_le_mul_left 2 (card_le_card hu))
    have hh' : (3:ℝ) * #(arc q (k+1)) ≤ 2 * #(arc q k) := by exact_mod_cast hh
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hh']) (by positivity)).trans h

theorem arc_small_explicit (hq : 65536 ≤ q) : (#(arc q 24):ℝ) ≤ (q:ℝ)/16384 := by
  rcases arc_small (q := q) 24 with h|h
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : #(arc q 24) * 16384 ≤ q)
  have hp : 0 ≤ (#(arc q 24):ℝ) := by positivity
  linarith only [h,hp]

noncomputable def decay : ℝ := 1 - 1/9007199254740992

theorem smoothing_exists : ∃ k : ℕ, 0 < k ∧ decay^k ≤ 1/16384 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [decay] : 0 ≤ decay) (by norm_num [decay] : decay < 1)
  exact (eventually_gt_atTop 0 |>.and
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16384)))).exists

noncomputable def smoothPower : ℕ := Classical.choose smoothing_exists

theorem smoothPower_pos : 0 < smoothPower := (Classical.choose_spec smoothing_exists).1

theorem fast_smooth (hq : 65536 ≤ q) :
    ∑ x : ZMod q, fast x ^ smoothPower ≤ (q:ℝ)/8192 := by
  have hb (x : ZMod q) : fast x ^ smoothPower ≤ ind (x ∈ arc q 24) + 1/16384 := by
    by_cases h : x ∈ arc q 24
    · rw [ind_of_true h]
      exact (pow_le_one₀ (fast_range x).1 (fast_range x).2).trans (by norm_num)
    rw [ind_of_false h,zero_add]
    rw [mem_arc,not_le] at h
    norm_num at h
    have he : fast x ≤ decay := by unfold decay; linarith
    exact (pow_le_pow_left₀ (fast_range x).1 he _).trans (Classical.choose_spec smoothing_exists).2
  refine (sum_le_sum (fun i _ => hb i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have he : ∑ x : ZMod q, ind (x ∈ arc q 24) = (#(arc q 24) : ℝ) := by
    simp [ind,arc]
  rw [he]
  linarith only [arc_small_explicit hq]

end Bernoulli
