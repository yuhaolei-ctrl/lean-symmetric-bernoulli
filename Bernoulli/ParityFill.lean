module

public import Bernoulli.ParityGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial number of summands suffices for large entropy

If the image in every quotient has log-cardinality at least a fraction
1/M of the dimension times log 2, then M^20 summands reach a log-cardinality
fraction of 1-1/M, up to an additive loss of M^20. Here M is a power of two.
-/

@[expose] public section

namespace Bernoulli.Parity

open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module F V] {A : Set V}

noncomputable def sums (A : Set V) : ℕ → Set V
  | 0 => A
  | m+1 => sums A m + sums A m

omit [Module F V] in
theorem sums_nonempty (ha : A.Nonempty) (m : ℕ) : (sums A m).Nonempty := by
  induction m with
  | zero => exact ha
  | succ m ih => exact ih.add ih

theorem Spread.iterate (ha : A.Nonempty) {ρ u : ℝ} (hr : ρ ∈ Set.Icc (0:ℝ) 1)
    (hu : 1-ρ ≤ u*ρ) (h : Spread A ρ 1) (m : ℕ) :
    ∃ σ ∈ Set.Icc (0:ℝ) 1, 1-σ ≤ ((12/13:ℝ)^m*u)*σ ∧
      Spread (sums A m) σ (2^m) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul,pow_zero]
    exact ⟨ρ,hr,hu,h⟩
  | succ m ih =>
    obtain ⟨σ,hσ,he,hg⟩ := ih
    rw [pow_succ',pow_succ',mul_assoc]
    exact ⟨gain σ,gain_range hσ,gain_odds hσ he,
      hg.double (sums_nonempty ha m) hσ (one_le_pow₀ (by norm_num))⟩

theorem odds_power (b : ℕ) : (12/13:ℝ)^(20*b) * 2^b ≤ (1/2:ℝ)^b := by
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem fill [Finite V] (ha : A.Nonempty) (b : ℕ)
    (h : Spread A ((1/2:ℝ)^b) 1) :
    (1-(1/2:ℝ)^b) * totalLog V - 2^(20*b) ≤ sizeLog (sums A (20*b)) := by
  have hr : (1/2:ℝ)^b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hu : 1-(1/2:ℝ)^b ≤ 2^b * (1/2:ℝ)^b := by
    rw [← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow]
    exact sub_le_self _ hr.1
  obtain ⟨σ,hσ,he,hs⟩ := h.iterate ha hr hu (20*b)
  have hl : 1-σ ≤ (1/2:ℝ)^b := he.trans ((mul_le_of_le_one_right
    (by positivity) hσ.2).trans (odds_power b))
  exact le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (by linarith only [hl] : 1-(1/2:ℝ)^b ≤ σ)
      (totalLog_nonneg V)) le_rfl) hs.self

end Bernoulli.Parity
