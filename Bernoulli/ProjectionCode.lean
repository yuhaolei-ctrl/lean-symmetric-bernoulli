module

public import Bernoulli.ProjectionEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Binning the projection at resolution 1/n
-/

@[expose] public section

namespace Bernoulli.Bulk

open Matrix Module Finset Parity

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
  {Q : Matrix I D ℝ} {n : ℕ}

noncomputable def code (Q : Matrix I D ℝ) (n : ℕ) (x : I → ℝ) (i : D) : ℤ :=
  ⌊(n:ℝ) * (Qᵀ *ᵥ x) i⌋

theorem code_box (hQ : Qᵀ * Q = 1) {x : I → ℝ} (hx : energy x ≤ 3*n) (i : D) :
    |code Q n x i| ≤ ((2*n^2+1:ℕ):ℤ) := by
  have h1 : ((Qᵀ *ᵥ x) i)^2 ≤ 3*n :=
    le_trans (single_le_sum (f := fun j => ((Qᵀ *ᵥ x) j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)) ((projected_energy hQ x).trans hx)
  have h2 : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (by nlinarith : n ≤ n^2)
  have h3 : |(Qᵀ *ᵥ x) i| ≤ 2*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [h1,h2,Nat.cast_nonneg (α := ℝ) n]
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 (Nat.cast_nonneg (α := ℝ) n)
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp h3).2 (Nat.cast_nonneg (α := ℝ) n)
  have ht : |(code Q n x i:ℝ)| ≤ 2*(n:ℝ)^2+1 := by
    unfold code
    rw [abs_le]
    exact ⟨by linarith only [h4,Int.lt_floor_add_one ((n:ℝ)*(Qᵀ *ᵥ x) i)],
      by linarith only [h5,Int.floor_le ((n:ℝ)*(Qᵀ *ᵥ x) i)]⟩
  exact_mod_cast ht

omit [DecidableEq D] in
theorem code_close {x y : I → ℝ} (h : code Q n x = code Q n y) :
    (n:ℝ)^2 * energy (Qᵀ *ᵥ (x-y)) ≤ Fintype.card D := by
  have ht (i : D) : ((n:ℝ) • (Qᵀ *ᵥ (x-y))) i ^ 2 ≤ 1 := by
    let a := (n:ℝ)*(Qᵀ *ᵥ x) i
    let b := (n:ℝ)*(Qᵀ *ᵥ y) i
    have he : (⌊a⌋:ℝ) = (⌊b⌋:ℝ) := congrArg (fun z : ℤ => (z:ℝ)) (congrFun h i)
    have h1 : |a-b| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [Int.floor_le a,Int.floor_le b,he,
        Int.lt_floor_add_one a,Int.lt_floor_add_one b]
    rw [Pi.smul_apply,smul_eq_mul,mulVec_sub,Pi.sub_apply,mul_sub]
    change (a-b)^2 ≤ 1
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow _)
  rw [← energy_smul,energy]
  simpa using sum_le_sum (s := univ) (fun i _ => ht i)

theorem residual_close {V : Space I} (hQ : Qᵀ * Q = 1) (hs : ∀ v ∈ V, ∃ c, Q *ᵥ c = v)
    {x y : I → ℝ} (h : code Q n x = code Q n y) :
    ∃ z, (∀ w ∈ V, w ⬝ᵥ z = 0) ∧ (n:ℝ)^2 * energy (x-y-z) ≤ Fintype.card D := by
  refine ⟨x-y-Q *ᵥ Qᵀ *ᵥ (x-y),?_,?_⟩
  · intro w hw
    obtain ⟨c,rfl⟩ := hs w hw
    exact project_residual hQ _ c
  · rw [sub_sub_cancel,isometry_energy hQ]
    exact code_close h

end Bernoulli.Bulk
