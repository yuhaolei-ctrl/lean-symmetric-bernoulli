module

public import Bernoulli.Typical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vectors whose image is supported on at most two positions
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

def Few (A : Sample I) (x : I → ℝ) :=
  ∃ E : Finset I, #E ≤ 2 ∧ ∀ i ∉ E, (bits A *ᵥ x) i = 0

omit [DecidableEq I] in
theorem signed_image (A : Sample I) (x : I → ℝ) (i : I) :
    (mat A *ᵥ x) i = (∑ j, x j) - 2*(bits A *ᵥ x) i := by
  simp only [mulVec,dotProduct,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : mat A i j - 1 = -2 * bits A i j := bit_sign _
  linarith only [congrArg (· * x j) h]

omit [DecidableEq I] in
theorem Few.constant (hx : Few A x) :
    ∃ E : Finset I, #E ≤ 2 ∧ ∀ i ∉ E, (mat A *ᵥ x) i = ∑ j, x j := by
  obtain ⟨E,hE,he⟩ := hx
  exact ⟨E,hE,fun i hi => by rw [signed_image,he i hi,mul_zero,sub_zero]⟩

omit [DecidableEq I] in
theorem Few.smul (hx : Few A x) (r : ℝ) : Few A (r • x) := by
  obtain ⟨E,hE,he⟩ := hx
  exact ⟨E,hE,fun i hi => by rw [mulVec_smul,Pi.smul_apply,he i hi,smul_zero]⟩

def Spread (ρ ε : ℝ) (B : Sample (Fin n)) :=
  ∀ v : Fin n → ℝ, energy v = 1 → Few B v →
    ∀ R ∈ thin (Fin n) ρ, ε ≤ mass Rᶜ v

theorem unit_close (hp : Precision δ (1/32) M) (hv : energy v = 1)
    (he : energy (v-w) ≤ 2/(M:ℝ)^2) : (6*(1/32:ℝ))^2 ≤ energy w := by
  have hm : 1/(M:ℝ)^2 ≤ ((1/32:ℝ)/2)^2 := by
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) hp.half 2
  have hz : energy v ≤ 2*energy (v-w) + 2*energy w := mass_triangle v w univ
  rw [show (2:ℝ) / (M:ℝ)^2 = 2*(1 / (M:ℝ)^2) by ring] at he
  linarith only [hm,he,hz,hv]

theorem sum_bound_fin (hv : energy v ≤ 1) : |∑ i, v i| ≤ n+2 :=
  (sum_bound hv).trans (by rw [Fintype.card_fin]; linarith)

end Bernoulli.Gap
