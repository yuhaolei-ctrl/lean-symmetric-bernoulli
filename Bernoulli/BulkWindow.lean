module

public import Bernoulli.InverseCluster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Matching the small-singular-value estimate to the pairing scales
-/

@[expose] public section

namespace Bernoulli.Bulk

open Parity

def width (l u : ℕ) : ℕ := 2^(l-6*u)
noncomputable def cutoff (u : ℕ) : ℝ := ((2:ℝ)^u)^222

def SpectralFailure (l u : ℕ) {n : ℕ} (B : Sample (Fin n)) : Prop :=
  ManySmall (cutoff u) (21 * width l u) B

variable {n l u : ℕ} (w : Window n l u)
include w

theorem width_range :
    n ≤ width l u * ((2:ℕ)^u)^6 ∧ width l u * ((2:ℕ)^u)^6 ≤ 2*n := by
  have := w.linear
  rw [width,← pow_mul,← pow_add,show l-6*u+u*6=l by omega]
  exact ⟨w.hi.le,w.lo⟩

theorem width_large : ((2:ℕ)^u)^240 ≤ width l u := by
  have := w.linear
  rw [width,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_le : cutoff u ≤ (n:ℝ)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) w.real_large 2)
  rw [cutoff,← pow_mul _ 200 2]
  exact pow_le_pow_right₀ w.one (by decide)

theorem cutoff_bound :
    4 * cutoff u ≤ (width l u:ℝ) * (1/((2:ℝ)^u)^6) * (1/((2:ℝ)^u)^6) := by
  have h1 : ((2:ℝ)^u)^240 ≤ width l u := by exact_mod_cast width_large w
  have h2 : (4:ℝ) ≤ ((2:ℝ)^u)^6 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (by decide : 1 ≤ 6))
    rw [pow_one]
    linarith only [w.base]
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  unfold cutoff
  refine le_trans ?_ h1
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add]
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (pow_add _ _ _).symm

theorem bulk_size :
    n ≤ 2^(width l u/2) ∧ n*u ≤ (width l u/2)*width l u := by
  have h1 : 2 ≤ (2:ℕ)^u := by
    have := w.small
    exact le_trans (show 2 ≤ (2:ℕ)^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : ((2:ℕ)^u)^7 ≤ width l u/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by positivity) (by decide : 8 ≤ 240)).trans (width_large w)
  have h3 : u ≤ (2:ℕ)^u := by exact_mod_cast w.u_le
  have h4 : l ≤ width l u/2 :=
    w.mid.trans ((Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) _).trans h2)
  refine ⟨w.hi.le.trans (Nat.pow_le_pow_right (by decide) h4),?_⟩
  refine (Nat.mul_le_mul (width_range w).1 h3).trans ?_
  rw [mul_assoc,← pow_succ,mul_comm]
  exact Nat.mul_le_mul_right _ h2

theorem spectral_tail :
    prob (SpectralFailure (n := n) l u) ≤ (1/2:ℝ)^(n*u) := by
  have hs : (n:ℝ) * (1/((2:ℝ)^u)^6) ≤ width l u := by
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast (width_range w).1
  have hh := bulk_tail (by unfold cutoff; positivity) (by positivity) (cutoff_bound w) hs
    (bulk_size w).1 (width l u)
  rw [show 20 * width l u + width l u = 21 * width l u by omega] at hh
  exact hh.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (bulk_size w).2)

end Bernoulli.Bulk
