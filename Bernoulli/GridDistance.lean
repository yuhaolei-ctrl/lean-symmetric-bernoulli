module

public import Bernoulli.NearGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance to a lattice span, measured by one extra Gram column
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D : Type} [Fintype I] [Fintype D] {L : Grid I} {v w : I → ℤ}

noncomputable def lengthSq (v : I → ℤ) := realVec v ⬝ᵥ realVec v

theorem lengthSq_nonneg (v : I → ℤ) : 0 ≤ lengthSq v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem lengthSq_neg (v : I → ℤ) : lengthSq (-v) = lengthSq v := by
  have he : realVec (-v) = -realVec v := by ext; simp [realVec]
  rw [lengthSq,lengthSq,he,neg_dotProduct,dotProduct_neg,neg_neg]

theorem lengthSq_scale (t : ℤ) (v : I → ℤ) : lengthSq (t • v) = (t:ℝ)^2 * lengthSq v := by
  rw [lengthSq,lengthSq,realVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    sq,mul_assoc]

theorem grow_distance (e : Basis D ℤ L) [DecidableEq D]
    (f : (I → ℤ) →ₗ[ℤ] ℤ) (hf : L ≤ LinearMap.ker f) (hv : f v ≠ 0) :
    let A := (frame e).map (Int.castRingHom ℝ)
    ∃ c : D → ℝ, (sqvol (grow L v):ℝ) =
      (sqvol L:ℝ) * ((realVec v - A *ᵥ c) ⬝ᵥ (realVec v - A *ᵥ c)) ∧
      ∀ x, (realVec v - A *ᵥ c) ⬝ᵥ (realVec v - A *ᵥ c) ≤
        (realVec v - A *ᵥ x) ⬝ᵥ (realVec v - A *ᵥ x) := by
  let A := (frame e).map (Int.castRingHom ℝ)
  have ha : 0 < (Aᵀ * A).det := (real_frame_det e).symm ▸ (Int.cast_pos.mpr (sqvol_pos L))
  obtain ⟨c,hc,hc'⟩ := gram_extension A (realVec v) ha
  exact ⟨c,by rw [real_grow_det e f hf hv,real_frame_det e] at hc; exact hc,hc'⟩

omit [Fintype I] in
theorem real_expansion (e : Basis D ℤ L) (hw : w ∈ L) :
    ∃ x, (frame e).map (Int.castRingHom ℝ) *ᵥ x = realVec w := by
  let y := e.equivFun ⟨w,hw⟩
  have he : frame e *ᵥ y = w := frame_apply e ⟨w,hw⟩
  refine ⟨(Int.castRingHom ℝ) ∘ y,?_⟩
  funext i
  rw [← RingHom.map_mulVec,he]
  rfl

theorem distance_bound (f : (I → ℤ) →ₗ[ℤ] ℤ) (hf : L ≤ LinearMap.ker f) (hv : f v ≠ 0)
    (hw : w ∈ L) (t : ℤ) :
    (t:ℝ)^2 * sqvol (grow L v) ≤ (sqvol L:ℝ) * lengthSq (t • v - w) := by
  have hp : (0:ℝ) < sqvol L := Int.cast_pos.mpr (sqvol_pos L)
  by_cases ht : t = 0
  · rw [ht,Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    exact mul_nonneg hp.le (lengthSq_nonneg _)
  let e := finBasis ℤ L
  let A := (frame e).map (Int.castRingHom ℝ)
  obtain ⟨c,hc,hm⟩ := grow_distance e f hf hv
  obtain ⟨x,hx⟩ := real_expansion e hw
  let y := (t:ℝ)⁻¹ • x
  have he : realVec (t • v - w) = (t:ℝ) • (realVec v - A *ᵥ y) := by
    rw [realVec_sub,realVec_smul,smul_sub,show y = _ from rfl,mulVec_smul,
      smul_inv_smul₀ (Int.cast_ne_zero.mpr ht)]
    exact congrArg (fun z => (t:ℝ) • realVec v - z) hx.symm
  rw [hc,lengthSq,he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have hu := mul_le_mul_of_nonneg_left (hm y) (mul_nonneg (sq_nonneg (t:ℝ)) hp.le)
  unfold A
  linarith only [hu]

end Bernoulli.Parity
