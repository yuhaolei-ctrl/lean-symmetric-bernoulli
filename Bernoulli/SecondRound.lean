module

public import Bernoulli.LargeContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refining an almost-period alphabet
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b m k n l u : ℕ}

noncomputable def pace (b : ℕ) : ℝ := 1 - 1/(4*4^b)

theorem pace_pos (b : ℕ) : 0 < pace b := by
  have : 1 ≤ (4:ℝ)^b := one_le_pow₀ (by norm_num)
  rw [pace,sub_pos,div_lt_iff₀ (by positivity)]
  linarith

theorem duration (b : ℕ) :
    pace b ^ (4*4^b*b) ≤ 1/(2:ℝ)^b := by
  rw [pow_mul,← one_pow b,← div_pow]
  apply pow_le_pow_left₀ (pow_nonneg (pace_pos b).le _)
  let t := 1/(4*(4:ℝ)^b)
  have h : 1+(4*4^b : ℕ)*t ≤ (1+t)^(4*4^b : ℕ) := by
    exact one_add_mul_le_pow (show (-2:ℝ) ≤ t by linarith [show 0 ≤ t by unfold t; positivity]) _
  have he : 1+(4*4^b : ℕ)*t = 2 := by
    unfold t
    push_cast
    field_simp
    ring
  rw [he] at h
  refine (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (pace_pos b).le _)).trans ?_
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg (pace_pos b).le (by unfold t; positivity))
  change (1-t)*(1+t) ≤ 1
  nlinarith [sq_nonneg t]

def Fine (b : ℕ) (v : ι → ℤ) (L : Finset ι) (x : ℤ) : Prop :=
  collision (walk v L) - corr (walk v L) x ≤ collision (walk v L) / (2*4^b)

theorem refine_one (b : ℕ) (v : ι → ℤ) (U : Finset ι) {T : Finset ι} (ht : T ⊆ U) :
    ∃ L ⊆ U, T ⊆ L ∧ #L ≤ #T+4*4^b*b ∧
      (collision (walk v L) ≤ collision (walk v T)/2^b ∨
        ∀ i ∈ U, i ∉ L → Fine b v L (v i)) := by
  classical
  let r := 4*4^b*b
  let D := U.powerset.filter fun L => T ⊆ L ∧ #L ≤ #T+r ∧
    collision (walk v L) ≤ collision (walk v T) * pace b ^ (#L-#T)
  have h : T ∈ D := mem_filter.mpr ⟨mem_powerset.mpr ht,Subset.rfl,Nat.le_add_right _ _,
    by simp⟩
  obtain ⟨L,hL,hmax⟩ := exists_max_image D card ⟨T,h⟩
  obtain ⟨hu,ht',hl,hc⟩ := mem_filter.mp hL
  refine ⟨L,mem_powerset.mp hu,ht',hl,?_⟩
  rcases hl.eq_or_lt with he|he
  · left
    rw [he,Nat.add_sub_cancel_left] at hc
    rw [div_eq_mul_one_div]
    exact hc.trans (mul_le_mul_of_nonneg_left (duration b) (collision_nonneg _))
  right
  intro i hi hne
  by_contra hf
  have hd : collision (walk v (insert i L)) ≤ collision (walk v L)*pace b := by
    rw [collision_insert v hne,pace]
    unfold Fine at hf
    push Not at hf
    linarith only [show collision (walk v L)/(2*4^b) =
      2*(collision (walk v L)*(1/(4*4^b))) by ring, hf]
  have hmem : insert i L ∈ D := by
    have htl := card_le_card ht'
    apply mem_filter.mpr
    rw [card_insert_of_notMem hne,show #L+1-#T = #L-#T+1 by omega,pow_succ,← mul_assoc]
    exact ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hu)),ht'.trans (subset_insert _ _),
      he,hd.trans (mul_le_mul_of_nonneg_right hc (pace_pos b).le)⟩
  have := hmax _ hmem
  rw [card_insert_of_notMem hne] at this
  omega

end Bernoulli.Arc
