module

public import Bernoulli.WordScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clustering before amplification
-/

@[expose] public section

namespace Bernoulli.Bulk

open Matrix Parity

variable {n l u : ℕ} {B : Sample (Fin n)} {J : Type} (w : Window n l u)
include w

theorem amplified_pair {x y : Fin n → Bool} {v : Fin n → ℝ}
    (hv : amplifiedCut l u * energy v ≤ 22*n) :
    |(colVec x - colVec y) ⬝ᵥ v| ≤ allowance n l u := by
  have hx : energy (colVec x - colVec y) ≤ 4*n := by
    have h1 := bit_energy x
    have h2 := bit_energy y
    rw [Fintype.card_fin] at h1 h2
    linarith only [h1,h2,energy_sub_bound (colVec x) (colVec y)]
  have h1 : ((colVec x - colVec y) ⬝ᵥ v)^2 * amplifiedCut l u ≤ 88 * (n:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right
      ((dot_sq (colVec x - colVec y) v).trans (mul_le_mul_of_nonneg_right hx (energy_nonneg _)))
      (show 0 ≤ amplifiedCut l u by unfold amplifiedCut; positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]
  have h2 : (88:ℝ) ≤ ((2:ℝ)^u)^2 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (show 1 ≤ 2 by decide))
    rw [pow_one]
    linarith only [w.base]
  have ha : 0 < amplification l u := by rw [amplification_eq]; exact Nat.two_pow_pos _
  rw [allowance,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((2:ℝ)^u)^2 by positivity)
  rw [mul_assoc,mul_pow,← pow_mul _ 2 2,← pow_mul _ 110 2,mul_assoc,← pow_add]
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (mul_comm _ _))

theorem amplified_cluster [Finite J] [Nonempty J] {x : J → Fin n → Bool}
    (hB : ¬BitSingular B) (hg : ¬AmplifiedFailure l u B) (hx : ∀ i, Within B (x i))
    (hr : 2 * (n:ℝ) ≤ totalLog J * 2^u) :
    ∃ S : Set J, S.Nonempty ∧ totalLog J ≤ 2 * sizeLog S ∧
      (n:ℝ) ≤ sizeLog S * 2^u ∧
      PairBound B (fun i : S => intCol (x i.val)) (allowance n l u) := by
  have hn : 0 < n := (Nat.two_pow_pos _).trans_le w.large
  obtain ⟨S,hS,hl,hc⟩ := inverse_cluster hn hB
    (show ¬ManySmall (amplifiedCut l u) (21 * width l u) B from fun e => hg e) (amp_le w) hx
  have h1 := mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^u)
  have hs : (n:ℝ) ≤ sizeLog S * 2^u := by linarith only [h1,hr,cluster_cost w]
  refine ⟨S,hS,?_,hs,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^u)
    linarith only [hs,h1,cluster_cost w]
  intro i j k t
  rw [dualPair,realVec_sub,realVec_sub,real_intCol,real_intCol,real_intCol,real_intCol,
    mulVec_sub]
  exact amplified_pair w (hc k k.property t t.property)

end Bernoulli.Bulk
