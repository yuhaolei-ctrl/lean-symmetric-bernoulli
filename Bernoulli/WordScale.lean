module

public import Bernoulli.WordRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stronger cutoff to control the accumulated pairings
-/

@[expose] public section

namespace Bernoulli.Bulk

open Parity

def amplification (l u : ℕ) := 2 * wordLength (5*u) (depth l)

noncomputable def amplifiedCut (l u : ℕ) : ℝ := (amplification l u:ℝ)^4 * ((2:ℝ)^u)^222

noncomputable def allowance (n l u : ℕ) :=
  (n:ℝ) / ((amplification l u:ℝ)^2 * ((2:ℝ)^u)^110)

def AmplifiedFailure (l u : ℕ) {n : ℕ} (B : Sample (Fin n)) : Prop :=
  ManySmall (amplifiedCut l u) (21 * width l u) B

theorem amplification_eq (l u : ℕ) : amplification l u = 2^(depth l + 100*u+1) := by
  rw [amplification,wordLength,← pow_add,← pow_succ',show 20*(5*u) = 100*u by omega]

theorem allowance_bound (n l u : ℕ) :
    (2*(wordLength (5*u) (depth l):ℝ))^2 * allowance n l u * ((2:ℝ)^u)^110 ≤ n := by
  have ha : 0 < amplification l u := by rw [amplification_eq]; exact Nat.two_pow_pos _
  have he : 2*(wordLength (5*u) (depth l):ℝ) = (amplification l u:ℝ) := by
    rw [amplification,Nat.cast_mul,Nat.cast_ofNat]
  rw [he,allowance]
  field_simp
  exact le_rfl

variable {n l u : ℕ} (w : Window n l u)
include w

theorem amp_le : amplifiedCut l u ≤ (n:ℝ)^2 := by
  have h1 := w.linear
  have h2 := w.small
  have hn := w.lo
  have hd : (amplification l u)^4 * ((2:ℕ)^u)^222 ≤ n := by
    rw [amplification_eq,← pow_mul,← pow_mul,← pow_add]
    have ht := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show (depth l+100*u+1)*4 + u*222 + 1 ≤ l by unfold depth; omega)
    rw [pow_succ] at ht
    omega
  have hh : amplifiedCut l u ≤ (n:ℝ) := by unfold amplifiedCut; exact_mod_cast hd
  exact hh.trans (by exact_mod_cast (by nlinarith : n ≤ n^2))

theorem amp_width :
    4 * amplifiedCut l u ≤ (width l u:ℝ) * (1/((2:ℝ)^u)^6) * (1/((2:ℝ)^u)^6) := by
  have h1 := w.linear
  have h2 := w.small
  have ht : 4 * (amplification l u ^ 4 * ((2:ℕ)^u)^222) * ((2:ℕ)^u)^6 *
      ((2:ℕ)^u)^6 ≤ width l u := by
    simp only [width,amplification_eq,show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    norm_num
    unfold depth
    omega
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  unfold amplifiedCut
  exact_mod_cast ht

theorem amplified_tail :
    prob (AmplifiedFailure (n := n) l u) ≤ (1/2:ℝ)^(n*u) := by
  have hs : (n:ℝ) * (1/((2:ℝ)^u)^6) ≤ width l u := by
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast (width_range w).1
  have hh := bulk_tail (by unfold amplifiedCut; positivity) (by positivity) (amp_width w) hs
    (bulk_size w).1 (width l u)
  rw [show 20 * width l u + width l u = 21 * width l u by omega] at hh
  exact hh.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (bulk_size w).2)

end Bernoulli.Bulk
