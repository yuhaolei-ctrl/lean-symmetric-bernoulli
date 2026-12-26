module

public import Bernoulli.FiniteInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance under translations restricts the Fourier support
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

abbrev Vec (I : Type) (q : ℕ) := I → ZMod q

variable {A : Matrix I I (ZMod q)} {b : Vec I q} {g : Vec I q → ℂ}

def Law (A : Matrix I I (ZMod q)) (b : Vec I q) (g : Vec I q → ℂ) :=
  ∀ x u, g (x + A *ᵥ u) = g x * stdAddChar (b ⬝ᵥ u)

theorem Law.support (h : Law A b g) (hs : Aᵀ = A)
    {v : Vec I q} (hc : coeff g v ≠ 0) : A *ᵥ v = b := by
  classical
  have ht (u : Vec I q) : coeff g v = coeff g v * stdAddChar (u ⬝ᵥ (b - A *ᵥ v)) := by
    let f := fun y => g y * stdAddChar (-(v ⬝ᵥ y))
    have he : coeff g v = cmean (fun y => f (y + A *ᵥ u)) :=
      (avg_equiv (Equiv.addRight (A *ᵥ u)) (f := fun y => f (y + A *ᵥ u)) (g := f)
        (fun _ => rfl)).symm
    nth_rw 1 [he]
    rw [coeff,← avg_mul]
    refine congrArg cmean ?_
    funext y
    have hu : v ⬝ᵥ (A *ᵥ u) = (A *ᵥ v) ⬝ᵥ u := by
      rw [dotProduct_mulVec,← mulVec_transpose,hs]
    rw [show f (y + A *ᵥ u) = g (y + A *ᵥ u)*stdAddChar (-(v ⬝ᵥ (y + A *ᵥ u))) from rfl,
      h,dotProduct_add,hu,dotProduct_comm u,sub_dotProduct]
    rw [show -(v ⬝ᵥ y + A *ᵥ v ⬝ᵥ u) = -(v ⬝ᵥ y) + -(A *ᵥ v ⬝ᵥ u) by ring,
      sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring
  have he : cmean (fun u => stdAddChar (u ⬝ᵥ (b - A *ᵥ v))) = 1 := by
    have hl (u : Vec I q) : stdAddChar (u ⬝ᵥ (b - A *ᵥ v)) = 1 :=
      mul_left_cancel₀ hc ((ht u).symm.trans (mul_one _).symm)
    simp only [hl,avg_const]
  rw [vector_char_mean] at he
  by_contra hn
  simp [sub_ne_zero.mpr (Ne.symm hn)] at he

def fiber (A : Matrix I I (ZMod q)) (b : Vec I q) :=
  univ.filter (fun v => A *ᵥ v = b)

@[simp] theorem mem_fiber {v : Vec I q} : v ∈ fiber A b ↔ A *ᵥ v = b := by
  simp [fiber]

theorem Law.formula (h : Law A b g) (hs : Aᵀ = A) (x) :
    g x = ∑ v ∈ fiber A b, coeff g v * stdAddChar (v ⬝ᵥ x) := by
  refine (reconstruct _ _).trans (sum_subset (subset_univ _) ?_).symm
  intro v _ hv
  rw [show coeff g v = 0 by by_contra he; exact hv (mem_fiber.mpr (h.support hs he)),zero_mul]

theorem fiber_le (A : Matrix I I (ZMod q)) (b) : #(fiber A b) ≤ #(fiber A 0) := by
  rcases (fiber A b).eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he,card_empty]; omega
  apply card_le_card_of_injOn (fun x => x - v)
  · intro x hx
    apply mem_fiber.mpr
    rw [mulVec_sub,mem_fiber.mp hx,mem_fiber.mp hv,sub_self]
  exact fun _ _ _ _ he => sub_left_inj.mp he

end Bernoulli.Orbit
