module

public import Bernoulli.WordCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Selecting the original low-height lattice before taking sums
-/

@[expose] public section

namespace Bernoulli.Parity

open Module

variable {n l u : ℕ} {J : Type} [Finite J] [Nonempty J]
  {X : J → Fin n → ℤ} (w : Window n l u)

theorem packing_cost (n u : ℕ) :
    (1/2:ℝ)^(5*u) * budget n (n*(2*1)) ≤ selectionLoss n 1 0 (5*u) (5*u) := by
  unfold selectionLoss stepCost liftCost
  have := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (by positivity))
  exact le_add_of_nonneg_left (by positivity)

include w

theorem word_source (hi : Function.Injective X) (hx : ∀ j i, |X j i| ≤ ((1:ℕ):ℤ))
    (hz : (n:ℝ) ≤ totalLog J * 2^u) :
    ∃ (S : Set J) (a : S), Spread (residues X a) ((1/2:ℝ)^(5*u)) 1 ∧
      (n:ℝ) ≤ finrank ℤ (lattice X S) * ((2:ℝ)^u)^2 ∧
      totalLog J ≤ 4 * finrank ℤ (lattice X S) ∧
      logSq (lattice X S) ≤ heightCost n (finrank ℤ (lattice X S)) 1 (5*u) l := by
  obtain ⟨S,a,he,hs⟩ := grid_slice X hx (ρ := (1/2:ℝ)^(5*u))
    ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  let L := lattice X S
  unfold stride at he
  rw [Fintype.card_fin] at he
  have hh := he.trans (add_le_add (box_log_rank hx hi a) (packing_cost n u))
  have h0 : ((0:ℕ):ℝ) * ((2:ℝ)^u)^110 ≤ n := by simp
  have hr := w.retained h0 hz hh
  have hp : 0 < finrank ℤ L := by
    have := w.rank_linear hr
    change 0 < finrank ℤ (lattice X S)
    omega
  refine ⟨S,a,hs,hr,?_,?_⟩
  · have hl : Real.log (2*((1:ℕ):ℝ)+1) ≤ 2 := by
      norm_num
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    have ht := hh.trans (add_le_add (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) le_rfl)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^u)
    linarith only [hz,w.loss h0,mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^u)]
  · have ht := packed_height hx (pack_residues hx a hs) hp
      ((Fintype.card_fin n).le.trans w.hi.le)
    rwa [Fintype.card_fin] at ht

end Bernoulli.Parity
