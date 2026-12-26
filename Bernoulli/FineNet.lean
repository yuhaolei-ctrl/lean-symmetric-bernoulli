module

public import Bernoulli.FractionalNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean nets at reciprocal integer resolution
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Arc Parity
variable {M : ℕ}

noncomputable def radius (I : Type) [Fintype I] (M : ℕ) : ℝ := M * √(Fintype.card I:ℝ)

noncomputable def fine (I : Type) [Fintype I] (M : ℕ) : Finset (I → ℝ) := by
  classical
  exact (mesh I M).image fun y => (radius I M)⁻¹ • y

theorem fine_card (I : Type) [Fintype I] (M : ℕ) :
    #(fine I M) ≤ (4096*M)^Fintype.card I := by
  classical
  exact card_image_le.trans (mesh_card I M)

theorem radius_sq (I : Type) [Fintype I] (M : ℕ) :
    radius I M ^ 2 = (M:ℝ)^2 * Fintype.card I := by
  rw [radius,mul_pow,sq_sqrt (Nat.cast_nonneg _)]

theorem scale_error (hm : 0 < M) (h : energy (radius I M • x - y) ≤ Fintype.card I) :
    energy (x - (radius I M)⁻¹ • y) ≤ 1/(M:ℝ)^2 := by
  by_cases hi : Nonempty I
  · have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hr : 0 < radius I M := by unfold radius; positivity
    have he := energy_smul (radius I M) (x - (radius I M)⁻¹ • y)
    rw [smul_sub,smul_inv_smul₀ hr.ne',radius_sq] at he
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hd
    linarith only [he,h]
  let : IsEmpty I := not_nonempty_iff.mp hi
  simp only [energy,univ_eq_empty,sum_empty]
  positivity

theorem fine_exists (hm : 0 < M) (hx : energy x ≤ 1) :
    ∃ y ∈ fine I M, energy (x - y) ≤ 1/(M:ℝ)^2 := by
  classical
  have he : energy (√(Fintype.card I:ℝ) • x) ≤ Fintype.card I := by
    rw [energy_smul,sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hx
  obtain ⟨y,hy,he⟩ := mesh_exists hm he
  rw [smul_smul] at he
  exact ⟨_,mem_image.mpr ⟨y,hy,rfl⟩,scale_error hm he⟩

end Bernoulli.Gap
