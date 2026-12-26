module

public import Bernoulli.TransformLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted Fourier bound for covariant functions
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

variable {A : Matrix I I (ZMod q)} {b : Vec I q} {g : Vec I q → ℂ}
variable {K M δ : ℝ}

theorem coeff_limit (g : Vec I q → ℂ) (v : Vec I q) :
    ‖coeff g v‖ ≤ mean (fun x => ‖g x‖) := by
  exact (avg_norm _).trans_eq (by simp only [norm_mul,char_norm,mul_one])

theorem Law.max (h : Law A b g) (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K)
    (hm : mean (fun x => ‖g x‖) ≤ M) (x) :
    ‖g x‖ ≤ K*M := by
  have hM := (mean_nonneg fun _ => norm_nonneg _).trans hm
  rw [h.formula hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => M) ?_).trans ?_)
  · intro v _
    rw [norm_mul,char_norm,mul_one]
    exact (coeff_limit _ _).trans hm
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (fiber_le _ _)).trans hK) hM

theorem Law.average (h : Law A b g) (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K)
    (hm : mean (fun x => ‖g x‖) ≤ M)
    (X : Ω → Vec I q) (f : Ω → ℂ) {η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hf : ∀ v, A *ᵥ v = b →
      ‖cmean (fun x => stdAddChar (v ⬝ᵥ X x) * f x)‖ ≤ δ + ind (v = 0)*η) :
    ‖cmean (fun x => g (X x) * f x)‖ ≤ (K*δ + η)*M := by
  classical
  have hM := (mean_nonneg fun _ => norm_nonneg _).trans hm
  have he (x) : g (X x)*f x = ∑ v ∈ fiber A b, coeff g v *
      (stdAddChar (v ⬝ᵥ X x) * f x) := by
    rw [h.formula hs,sum_mul]
    simp only [mul_assoc]
  simp_rw [he,cmean_sum (fiber A b) (fun v x => coeff g v *
      (stdAddChar (v ⬝ᵥ X x) * f x)),cmean_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun v => (δ + ind (v = 0)*η)*M) ?_).trans ?_)
  · intro v hv
    rw [norm_mul,mul_comm]
    exact mul_le_mul (hf v (mem_fiber.mp hv)) ((coeff_limit _ _).trans hm)
      (norm_nonneg _) (add_nonneg hδ (mul_nonneg (ind_nonneg _) hη))
  rw [← sum_mul,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  have ht : (∑ v ∈ fiber A b, ind (v = 0)) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ind_nonneg _)).trans ?_
    rw [sum_eq_single_of_mem 0 (mem_univ _) (fun i _ hi => ind_of_false hi)]
    exact ind_le _
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (fiber_le _ _)).trans hK) hδ)
      (mul_le_of_le_one_left hη ht)) hM

end Bernoulli.Orbit
