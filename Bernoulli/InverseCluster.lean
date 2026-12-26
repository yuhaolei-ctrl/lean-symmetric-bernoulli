module

public import Bernoulli.ProjectionCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A large subfamily with small inverse-image diameter
-/

@[expose] public section

namespace Bernoulli.Bulk

open Matrix Module Parity

variable {n r : ℕ} {T : ℝ} {B : Sample (Fin n)}

theorem near_image (hB : ¬BitSingular B) {x y : Fin n → Bool} {z : Fin n → ℝ}
    (hc : (n:ℝ)^2 * energy (solveCol B x - solveCol B y - z) ≤ n)
    (hz : T * energy z ≤ energy (bits B *ᵥ z)) (ht : T ≤ (n:ℝ)^2) :
    T * energy (solveCol B x - solveCol B y) ≤ 22 * n := by
  let v := solveCol B x - solveCol B y
  have h1 : energy (bits B *ᵥ v) ≤ 4*n := by
    unfold v
    rw [mulVec_sub,solveCol_eq hB,solveCol_eq hB]
    have ht := bit_energy x
    have hu := bit_energy y
    rw [Fintype.card_fin] at ht hu
    linarith only [energy_sub_bound (colVec x) (colVec y),ht,hu]
  have h2 := bits_energy B (v-z)
  rw [Fintype.card_fin] at h2
  have h3 : energy (bits B *ᵥ z) ≤ 10*n := by
    have h4 := energy_sub_bound (bits B *ᵥ v) (bits B *ᵥ (v-z))
    rw [← mulVec_sub,sub_sub_cancel] at h4
    change (n:ℝ)^2 * energy (v-z) ≤ n at hc
    linarith only [h4,h2,hc,h1]
  change T * energy v ≤ _
  by_cases h : 0 ≤ T
  · have h4 := energy_sum_bound (v-z) z
    rw [sub_add_cancel] at h4
    change (n:ℝ)^2 * energy (v-z) ≤ n at hc
    have h5 := (mul_le_mul_of_nonneg_right ht (energy_nonneg _)).trans hc
    linarith only [mul_le_mul_of_nonneg_left h4 h,hz,h3,h5]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (energy_nonneg _))
    (by positivity)

/-- Includes the weighted truncation and all solutions of norm at most the dimension. -/
def Within {I : Type} [Fintype I] [DecidableEq I] (D : Sample I) (y : I → Bool) :=
  Short D y ∨ energy (solveCol D y) ≤ (Fintype.card I:ℝ)^2

variable {J : Type} [Finite J] [Nonempty J] {x : J → Fin n → Bool}

theorem inverse_cluster (hn : 0 < n) (hB : ¬BitSingular B) (h : ¬ManySmall T r B) (ht : T ≤ (n:ℝ)^2)
    (hx : ∀ i, Within B (x i)) :
    ∃ S : Set J, S.Nonempty ∧
      totalLog J ≤ sizeLog S + r * Real.log (2*((2*n^2+1:ℕ):ℝ)+1) ∧
      ∀ i ∈ S, ∀ j ∈ S, T * energy (solveCol B (x i) - solveCol B (x j)) ≤ 22*n := by
  obtain ⟨U,hu,he⟩ := expansion h
  obtain ⟨Q,hQ,_,hs⟩ := isometry U
  let f := fun i => code Q n (solveCol B (x i))
  obtain ⟨S,hS,hc,hl⟩ := log_fiber f
  have hb : ∀ i j, |f i j| ≤ ((2*n^2+1:ℕ):ℤ) := by
    intro i
    apply code_box hQ
    rcases hx i with hh|hh
    · rw [Short,Fintype.card_fin] at hh
      have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [hh,ht]
    rw [Fintype.card_fin] at hh
    linarith only [hh,sq_nonneg (n:ℝ)]
  have h1 := basic_choices f hb
  rw [Fintype.card_fin] at h1
  have hm := U.finrank_le
  rw [finrank_pi,Fintype.card_fin] at hm
  refine ⟨S,hS,hl.trans (add_le_add le_rfl (h1.trans ?_)),?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu.le)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
  intro i hi j hj
  obtain ⟨z,hz,hz'⟩ := residual_close hQ hs (hc i hi j hj)
  rw [Fintype.card_fin] at hz'
  exact near_image hB (hz'.trans (Nat.cast_le.mpr hm)) (he z hz) ht

end Bernoulli.Bulk
