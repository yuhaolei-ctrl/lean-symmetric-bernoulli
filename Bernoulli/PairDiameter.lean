module

public import Bernoulli.BulkWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Bounding integral pairings of differences of short inverse images
-/

@[expose] public section

namespace Bernoulli

open Matrix

def intCol {I : Type} (x : I → Bool) (i : I) : ℤ := if x i then 1 else 0

theorem real_intCol {I : Type} (x : I → Bool) : realVec (intCol x) = colVec x := by
  funext i
  simp [intCol,realVec,colVec,bit]

theorem intCol_inj {I : Type} : Function.Injective (intCol (I := I)) := by
  intro x y he
  funext i
  apply bit_injective
  change colVec x i = colVec y i
  rw [← real_intCol,he,real_intCol]

theorem intCol_sub {I : Type} (x y : I → Bool) (i : I) :
    |(intCol x - intCol y) i| ≤ 1 := by
  cases h : x i <;> cases g : y i <;> norm_num [intCol,h,g]

namespace Bulk

open Parity

variable {n l u : ℕ} (w : Window n l u)

noncomputable def cap (n u : ℕ) := ⌊(n:ℝ) / ((2:ℝ)^u)^110⌋₊

theorem cap_le (n u : ℕ) : (cap n u:ℝ) * ((2:ℝ)^u)^110 ≤ n :=
  (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

include w

theorem pair_cap {x y : Fin n → Bool} {v : Fin n → ℝ} {t : ℤ}
    (h : (t:ℝ) = (colVec x - colVec y) ⬝ᵥ v)
    (hv : cutoff u * energy v ≤ 22*n) : |t| ≤ (cap n u:ℤ) := by
  have hx : energy (colVec x - colVec y) ≤ 4*n := by
    have h1 := bit_energy x
    have h2 := bit_energy y
    rw [Fintype.card_fin] at h1 h2
    linarith only [h1,h2,energy_sub_bound (colVec x) (colVec y)]
  have h1 : (t:ℝ)^2 * cutoff u ≤ 88 * (n:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right
      ((dot_sq (colVec x - colVec y) v).trans (mul_le_mul_of_nonneg_right hx (energy_nonneg _)))
      (show 0 ≤ cutoff u by unfold cutoff; positivity)
    rw [h]
    linarith only [hh,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]
  have h2 : (88:ℝ) ≤ ((2:ℝ)^u)^2 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (show 1 ≤ 2 by decide))
    rw [pow_one]
    linarith only [w.base]
  have h3 : |(t:ℝ)| * ((2:ℝ)^u)^110 ≤ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,← pow_mul _ 110 2]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((2:ℝ)^u)^2 by positivity)
    rw [mul_assoc,← pow_add]
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hh : t.natAbs ≤ cap n u := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact h3
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh

theorem cluster_cost :
    (21 * width l u:ℕ) * Real.log (2*((2*n^2+1:ℕ):ℝ)+1) * 2^u ≤ n := by
  have he : 2*((2*n^2+1:ℕ):ℝ)+1 ≤ 7*((n:ℝ)+1)^2 := by
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num : (7:ℝ) ≠ 0) (by positivity),Real.log_pow] at hh
  have h1 : Real.log (2*((2*n^2+1:ℕ):ℝ)+1) ≤ 10*(2:ℝ)^u := by
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7),
      w.log_upper.trans w.mid_real,w.one]
  have h2 : (420:ℝ) ≤ ((2:ℝ)^u)^4 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (show 1 ≤ 4 by decide))
    rw [pow_one]
    linarith only [w.base]
  have h3 : (width l u:ℝ) * ((2:ℝ)^u)^6 ≤ 2*n := by exact_mod_cast (width_range w).2
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity :
    (0:ℝ) ≤ width l u * ((2:ℝ)^u)^2)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h3,h4,mul_le_mul_of_nonneg_right h1 (by positivity :
    (0:ℝ) ≤ width l u * (2:ℝ)^u)]

end Bulk

end Bernoulli
