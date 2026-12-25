module

public import Bernoulli.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulling back a box under an integer approximation
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Finset

variable {D : Type} [Fintype D] [DecidableEq D] {A : Matrix D D ℝ}
  {M : Matrix D D ℤ} {q : ℕ}

theorem near_identity {B : Matrix D D ℝ}
    (hh : ∀ i j, |(B - 1) i j| ≤ ((Fintype.card D:ℝ)+1)⁻¹)
    {R : ℝ} (hr : 0 ≤ R) {x : D → ℝ} (hx : ∀ i, |x i| ≤ R) (i : D) :
    |(B *ᵥ x) i| ≤ 2*R := by
  let t := ((Fintype.card D:ℝ)+1)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hh' : |((B - 1) *ᵥ x) i| ≤ R := by
    change |∑ j, (B - 1) i j * x j| ≤ R
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ => t*R) (fun j _ => ?_)).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (hh i j) (hx j) (abs_nonneg _) ht
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    apply mul_le_of_le_one_left hr
    rw [show t = _ from rfl,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [sub_mulVec,one_mulVec,Pi.sub_apply] at hh'
  calc
    _ = |(B *ᵥ x) i - x i + x i| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hh' (hx i)).trans_eq (two_mul R).symm)

theorem mesh_preimage (hq : 0 < q) (hm : (rescale M q).det ≠ 0)
    (ha : ∀ i j, |(A * (rescale M q)⁻¹ - 1) i j| ≤ ((Fintype.card D:ℝ)+1)⁻¹)
    {R : ℕ} {z : D → ℤ} (hz : ∀ i, |(M *ᵥ z) i| ≤ ((q*R:ℕ):ℤ)) (i : D) :
    |(A *ᵥ realVec z) i| ≤ 2*(R:ℝ) := by
  let B := rescale M q
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hm
  have hx (j : D) : |(B *ᵥ realVec z) j| ≤ (R:ℝ) := by
    change |(((q:ℝ)⁻¹ • M.map (Int.castRingHom ℝ)) *ᵥ ((Int.castRingHom ℝ) ∘ z)) j| ≤ _
    rw [smul_mulVec,Pi.smul_apply,smul_eq_mul,← RingHom.map_mulVec,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)⁻¹)]
    rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < q)]
    change |((M *ᵥ z) j:ℝ)| ≤ _
    exact_mod_cast hz j
  have he := near_identity ha (Nat.cast_nonneg R) hx i
  rw [mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one] at he
  exact he

theorem mesh_det (hq : 0 < q) (hm : (rescale M q).det ≠ 0) :
    M.det ≠ 0 ∧ |(rescale M q).det| = (M.det.natAbs:ℝ) / (q:ℝ)^Fintype.card D := by
  have he : (rescale M q).det = (q:ℝ)⁻¹^Fintype.card D * M.det := by
    rw [rescale,Matrix.det_smul]
    exact congrArg _ (RingHom.map_det (Int.castRingHom ℝ) M).symm
  constructor
  · intro hz
    simp [he,hz] at hm
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)⁻¹^Fintype.card D),inv_pow,
    div_eq_inv_mul]
  simp

end Bernoulli.Parity
