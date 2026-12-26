module

public import Bernoulli.FineNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nets concentrated on a prescribed coordinate set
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

noncomputable def onSet (U : Finset I) (x : I → ℝ) (i : U) := x i

noncomputable def extend (U : Finset I) (v : U → ℝ) (i : I) :=
  if hi : i ∈ U then v ⟨i,hi⟩ else 0

noncomputable def supported (U : Finset I) (M : ℕ) : Finset (I → ℝ) := by
  classical
  exact (fine U M).image (extend U)

theorem supported_card (U : Finset I) (M : ℕ) : #(supported U M) ≤ (4096*M)^#U := by
  classical
  rw [supported,← Fintype.card_coe U]
  refine card_image_le.trans ?_
  exact fine_card U M

theorem fixed_support (h : y ∈ supported U M) : keep U y = y := by
  classical
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  ext i
  by_cases h : i ∈ U <;> simp [keep,extend,h]

omit [Fintype I] [DecidableEq I] in
theorem restricted_mass (U : Finset I) (x : I → ℝ) : energy (onSet U x) = mass U x :=
  (sum_subtype U (fun _ => Iff.rfl) (fun i => x i ^ 2)).symm

theorem extended_error (U : Finset I) (x : I → ℝ) (v : U → ℝ) :
    energy (x - extend U v) = energy (onSet U x - v) + mass Uᶜ x := by
  rw [← mass_compl U,← restricted_mass]
  apply congrArg₂ (· + ·)
  · congr 1
    ext i
    simp [onSet,extend,i.property]
  exact sum_congr rfl fun i hi => by simp [extend,mem_compl.mp hi]

theorem supported_exists (hM : 0 < M) (hx : energy x ≤ 1) (U : Finset I) :
    ∃ y ∈ supported U M, energy (x-y) ≤ 1/(M:ℝ)^2 + mass Uᶜ x := by
  classical
  have he : energy (onSet U x) ≤ 1 := by rw [restricted_mass]; exact (mass_le _ _).trans hx
  obtain ⟨v,hv,h⟩ := fine_exists hM he
  exact ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,(extended_error _ _ _).trans_le (add_le_add h le_rfl)⟩

end Bernoulli.Gap
