module

public import Bernoulli.AxisProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cost of a coordinate and its common denominator
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I : Type} [Fintype I] [DecidableEq I] {U V T : Grid I} {b : ℕ} {j : I}

theorem shadow_cost_axis (hj : axis j ∈ V) (b : ℕ) :
    charge b V = charge b (shadow V j) + Real.log b := by
  have hh : grow V (axis j) = V :=
    sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hj))
  have he := shadow_sqvol V j
  have hr := shadow_rank V j
  rw [hh] at he hr
  rw [charge,charge,logSq,logSq,he,hr,Nat.cast_add,Nat.cast_one]
  ring

theorem shadow_cost_graph (hs : Separated V) (hj : axis j ∉ V) (b : ℕ) :
    sqvol (shadow V j) ≤ sqvol V ∧
    charge b V - charge b (shadow V j) = logSq V - logSq (shadow V j) := by
  obtain ⟨f,hf,hv⟩ := hs _ hj
  have hr := shadow_rank V j
  rw [grow_rank f hf hv] at hr
  constructor
  · have hd := distance_bound f hf hv V.zero_mem 1
    rw [shadow_sqvol,one_smul,sub_zero,length_axis,mul_one,Int.cast_one,one_pow,one_mul] at hd
    exact_mod_cast hd
  · rw [charge,charge,Nat.succ.inj hr]
    ring

theorem shadow_cost (hs : Separated V) (hb : 0 < b) (j : I) :
    charge b (shadow V j) ≤ charge b V := by
  by_cases hj : axis j ∈ V
  · rw [shadow_cost_axis hj]
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b from hb)))
  obtain ⟨he,hh⟩ := shadow_cost_graph hs hj b
  have hm : logSq (shadow V j) ≤ logSq V :=
    Real.log_le_log (Int.cast_pos.mpr (sqvol_pos _)) (Int.cast_le.mpr he)
  linarith

theorem cheap_shadow (hb : 0 < b) (h : Cheapest T (b*b) U)
    (hs : Separated V) (ht : T ≤ shadow V j)
    (hl : charge b V - charge b (minimum T b) < Real.log b) :
    axis j ∉ V ∧ ∃ d : ℕ, 0 < d ∧ d ≤ b ∧
      (d:ℝ)^2 * sqvol V ≤ (b:ℝ) * sqvol (shadow V j) ∧
      ∀ x ∈ U, (d:ℤ) • x ∈ shadow V j := by
  have hm := (minimum_spec T hb).le_charge hb ht
  have hj : axis j ∉ V := by
    intro ha
    rw [shadow_cost_axis ha] at hl
    linarith
  refine ⟨hj,?_⟩
  obtain ⟨he,hc⟩ := shadow_cost_graph hs hj b
  obtain ⟨hr,hy⟩ := common_rank hb h ht (by linarith only [hl,shadow_cost hs hb j])
  obtain ⟨d,hd,hD,hh⟩ := lattice_multiplier (inf_le_left : U ⊓ shadow V j ≤ U) hr
  have hp (W : Grid I) : (0:ℝ) < sqvol W := Int.cast_pos.mpr (sqvol_pos W)
  have hx : logSq (U ⊓ shadow V j) - logSq U = 2 * Real.log (d:ℝ) := by
    rw [logSq,logSq,hD,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      Real.log_mul (hp _).ne' (by positivity),Real.log_pow]
    push_cast
    ring
  have hd' : (d:ℝ)^2 * sqvol V ≤ (b:ℝ) * sqvol (shadow V j) := by
    apply (Real.log_le_log_iff (mul_pos (by positivity) (hp _))
      (mul_pos (by positivity) (hp _))).mp
    rw [Real.log_mul (by positivity) (hp _).ne',Real.log_mul (by positivity) (hp _).ne',
      Real.log_pow]
    push_cast
    unfold logSq at hc hy hx
    linarith only [hl,hc,hy,hx]
  refine ⟨d,hd,?_,hd',fun x hx => (hh x hx).2⟩
  have ht' : (d:ℝ)^2 ≤ b := le_of_mul_le_mul_right
    (hd'.trans (mul_le_mul_of_nonneg_left (Int.cast_le.mpr he) (by positivity))) (hp V)
  have hn : d^2 ≤ b := by exact_mod_cast ht'
  exact (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) d).trans hn

end Bernoulli.Parity
