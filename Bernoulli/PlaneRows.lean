module

public import Bernoulli.ShortRack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting deterministic equations from a plane
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

omit [NeZero q] in
theorem rack_rank (w : Scale n l u) (h : Cover u v U) :
    tested n ≤ finrank ℤ (rack U) := by
  by_contra! ht
  have ha : n ≤ 10^7 * finrank ℤ U := by have := h.wide; unfold target at *; omega
  have hb : 10^8 * finrank ℤ (rack U) ≤ n := by unfold tested at ht; omega
  have hr : (n:ℝ) ≤ 2*10^7*((finrank ℤ U:ℝ) - finrank ℤ (rack U)) := by
    have h1 : (n:ℝ) ≤ 10^7 * finrank ℤ U := by exact_mod_cast ha
    have h2 : 10^8 * (finrank ℤ (rack U):ℝ) ≤ n := by exact_mod_cast hb
    linarith only [h1,h2,Nat.cast_nonneg (α := ℝ) n]
  have hg := digit_coverage U l
  rw [binary_total,residue_dim] at hg
  have h1 : (finrank ℤ U:ℝ) ≤ n := Nat.cast_le.mpr ((grid_le U).trans_eq (Fintype.card_fin _))
  have h2 : log 8 + log 2 ≤ 8 := by
    linarith only [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have h3 : (n:ℝ) ≤ 4*10^7*(finrank ℤ U*log 2 - sizeLog (ballDigits U (l+1))) := by
    have h4 := Nat.cast_le (α := ℝ) |>.mpr (Submodule.finrank_mono (rack_le U))
    linarith only [hr,rack_log w U,mul_le_mul_of_nonneg_right log_two_gt_d9.le
      (sub_nonneg.mpr h4)]
  have h5 : 10^10 * (u:ℝ)^6 ≤ l := by
    linarith only [mul_le_mul_of_nonneg_right w.hu (show (0:ℝ) ≤ (u:ℝ)^6 by positivity),
      w.pow (a := 7) (by decide),show (0:ℝ) ≤ (u:ℝ)^6 by positivity]
  obtain ⟨V,_,hv⟩ := h.approx
  linarith only [hg,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (finrank ℤ U)),
    log_two_lt_d9,mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (l:ℝ)+1),
    mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n),hv.height,
    mul_le_mul_of_nonneg_right w.hl (Nat.cast_nonneg (α := ℝ) n),w.hn]

def Frame (U : Parity.Grid (Fin n)) (f : Fin (tested n) → Fin n → ℤ) :=
  (∀ i, f i ∈ U) ∧ (∀ i j, |f i j| ≤ (radius n:ℤ)) ∧ LinearIndependent ℝ (realVec ∘ f)

noncomputable def rows (U : Parity.Grid (Fin n)) : Fin (tested n) → Fin n → ℤ := by
  classical
  exact if h : ∃ f, Frame U f then h.choose else 0

omit [NeZero q] in
theorem rows_spec (w : Scale n l u) (h : Cover u v U) : Frame U (rows U) := by
  obtain ⟨x,hx,hh,hi⟩ := tuple_exists (rack_generated U) (rack_rank w h)
  have he : ∃ f, Frame U f := ⟨x,fun i => rack_le U (hx i),hh,hi⟩
  rw [rows,dite_eq_left he]
  exact he.choose_spec

end Bernoulli.Cube
