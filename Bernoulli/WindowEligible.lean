module

public import Bernoulli.WindowRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The number of vectors recorded for each rank
-/

@[expose] public section

namespace Bernoulli.Parity.Window

open Module

variable {n l u : ℕ} (w : Window n l u)
include w

theorem record {L : Grid (Fin n)} (hg : Generated L 2)
    (hr : (n:ℝ) ≤ finrank ℤ L * ((2:ℝ)^u)^2)
    (hh : logSq L ≤ heightCost n (finrank ℤ L) 1 (5*u) l) :
    ∃ t, finrank ℤ L ≤ 20000000000 * t ∧ Eligible (firstPrice u) (secondPrice u) 2 u t L ∧
      100000000 * overhead n (secondPrice u) (priceDigits u) (l/16) (ruleRadius l u) ≤ (t:ℝ) ∧
      200000000 * (t:ℝ) * Real.log (2*((2:ℕ):ℝ)+1) ≤ n := by
  let r := finrank ℤ L
  let t := r/10000000000
  have h1 : 100000000000000000000 * (u+1) ≤ r := w.rank_linear hr
  have ht : r ≤ 20000000000 * t := by unfold t; omega
  have hn : 10000000000 * t ≤ n := by
    have hd : r ≤ n := (grid_le L).trans (Fintype.card_fin _).le
    unfold t
    omega
  have h2 : (r:ℝ) ≤ 20000000000 * t := by exact_mod_cast ht
  have h3 : 10000000000 * (t:ℝ) ≤ n := by exact_mod_cast hn
  have h4 := hh.trans (w.height hr)
  have h5 := log_power_lower (1000000000000000*u)
  have h6 := log_power_upper (1000000000000000*u)
  have h7 := log_power_lower (100000000000000000000000000*u)
  change (_:ℝ) ≤ 2 * Real.log (firstPrice u) at h5
  change Real.log (firstPrice u) ≤ _ at h6
  change (_:ℝ) ≤ 2 * Real.log (secondPrice u) at h7
  push_cast at h5 h6 h7
  have ht0 := Nat.cast_nonneg (α := ℝ) t
  have hu := Nat.cast_nonneg (α := ℝ) u
  have hr0 := Nat.cast_nonneg (α := ℝ) r
  have h8 := mul_le_mul_of_nonneg_right h2 hu
  change logSq L ≤ 250 * (r:ℝ) * u at h4
  refine ⟨t,ht,⟨hg,Nat.div_le_self _ _,by unfold t; omega,?_,?_⟩,?_,?_⟩
  · linarith only [h4,h8,mul_le_mul_of_nonneg_left h5 ht0,mul_nonneg ht0 hu]
  · change logSq L + (r:ℝ) * Real.log (firstPrice u) ≤ _
    linarith only [h4,h8,mul_le_mul_of_nonneg_left h6 hr0,
      mul_le_mul_of_nonneg_left h7 ht0,mul_nonneg ht0 hu]
  · apply le_of_mul_le_mul_right _ (show 0 < ((2:ℝ)^u)^2 by positivity)
    change (n:ℝ) ≤ r * ((2:ℝ)^u)^2 at hr
    have h9 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ((2:ℝ)^u))
    linarith only [h9,hr,w.overhead_bound,mul_nonneg ht0 (sq_nonneg ((2:ℝ)^u))]
  · have he : Real.log (2*((2:ℕ):ℝ)+1) ≤ 4 := by
      norm_num
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
    linarith only [mul_le_mul_of_nonneg_left he ht0,h3,ht0]

end Bernoulli.Parity.Window
