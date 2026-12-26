module

public import Bernoulli.ComplexMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier inversion for scalar and vector functions
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

theorem exact_recovery {V : Type} [Fintype V] (φ : V → V → ℂ)
    (ψ : V → V → ℂ)
    (hφ : ∀ x y, cmean (fun a => ψ a y * φ a x) = (ind (x = y):ℂ))
    (g : V → ℂ) (x : V) :
    g x = ∑ a, cmean (fun y => g y * ψ a y) * φ a x := by
  classical
  symm
  simp_rw [← avg_mul,mul_assoc]
  rw [← cmean_sum univ (fun a y => g y * (ψ a y * φ a x))]
  simp_rw [← mul_sum]
  rw [cmean, sum_div]
  have he (y : V) : (∑ a, ψ a y * φ a x)/(Nat.card V : ℂ) = (ind (x = y):ℂ) := hφ x y
  simp_rw [mul_div_assoc,he]
  simp [ind,apply_ite Complex.ofReal]

noncomputable def coeff (g : (I → ZMod q) → ℂ) (v : I → ZMod q) :=
  cmean (fun y => g y * stdAddChar (-(v ⬝ᵥ y)))

theorem reconstruct (g : (I → ZMod q) → ℂ) (x : I → ZMod q) :
    g x = ∑ v, coeff g v * stdAddChar (v ⬝ᵥ x) := by
  apply exact_recovery (fun v x => stdAddChar (v ⬝ᵥ x)) (fun v y => stdAddChar (-(v ⬝ᵥ y)))
  intro x y
  simp_rw [← AddChar.map_add_eq_mul,neg_add_eq_sub,← dotProduct_sub]
  rw [vector_char_mean,sub_eq_zero]

theorem decode (g : ZMod q → ℂ) (x : ZMod q) :
    g x = ∑ v, cmean (fun y => g y * stdAddChar (-(v * y))) * stdAddChar (v * x) := by
  apply exact_recovery (fun v x => stdAddChar (v*x)) (fun v y => stdAddChar (-(v*y)))
  intro x y
  simp_rw [← AddChar.map_add_eq_mul,neg_add_eq_sub,← mul_sub]
  rw [char_mean,sub_eq_zero]

end Bernoulli.Orbit
