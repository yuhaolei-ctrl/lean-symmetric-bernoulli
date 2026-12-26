module

public import Bernoulli.ModerateBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a fine enough grid to exploit the gap between two dimensions
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}
variable {X Y C : ℝ} {P : Finset (Fin n)}

structure Budget (α ε δ q h : ℝ) (M : ℕ) : Prop where
  pos : 0 < h
  precise : Precision δ h M
  close : 2/(M:ℝ)^2 ≤ min 1 (ε/8)
  price : log 4096 + log (3*h*M/q) + 6 ≤ α/2 * log M
  offset : 1 ≤ 3*h*M/q

theorem precision_ratio (hM : 0 < M) (hC : 2 ≤ C)
    (hc : 640000 ≤ δ*C^2) : Precision δ (C/M) M := by
  have hp : 0 < (M:ℝ) := by positivity
  refine ⟨hM,?_,?_⟩
  · field_simp
    linarith only [hC]
  field_simp
  linarith only [hc]

theorem accuracy (hα : 0 < α) (hε : 0 < ε) (hd : 0 < δ) (hq : 0 < q) :
    ∃ (h : ℝ) (M : ℕ), Budget α ε δ q h M := by
  let C := max (max 2 q) (√(640000/δ))
  have hc : 2 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hc' : q ≤ C := le_max_of_le_left (le_max_right _ _)
  have hC : 640000 ≤ δ*C^2 := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (sqrt_le_iff.mp (show √(640000/δ) ≤ C from le_max_right _ _)).2
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := ((Real.tendsto_log_atTop.comp ht).const_mul_atTop (half_pos hα)).eventually
    (eventually_ge_atTop (log 4096 + log (3*C/q) + 6))
  have he := (ht.const_div_atTop 2).eventually
    (gt_mem_nhds (show (0:ℝ) < min 1 (ε/8) by positivity))
  obtain ⟨M,⟨hl,he⟩,hm⟩ := ((hl.and he).and (eventually_ge_atTop 1)).exists
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hb : 3*(C/M)*M = 3*C := by field_simp
  refine ⟨C/M,M,div_pos (by linarith) hp,precision_ratio hm hc hC,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by norm_num) hp (le_self_pow₀ h1 (by decide))).trans he.le
  · rw [hb]; exact hl
  rw [hb,le_div_iff₀ hq]
  linarith only [hc',hq]

end Bernoulli.Gap
