module

public import Bernoulli.ArcTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional complex averages and resampling a block
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

theorem avg_comm (f : Ω → Γ → ℂ) :
    cmean (fun x => cmean (f x)) = cmean (fun y => cmean (fun x => f x y)) := by
  simp only [cmean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

theorem avg_prod (f : Ω → Γ → ℂ) :
    cmean (fun p : Ω × Γ => f p.1 p.2) = cmean (fun x => cmean (f x)) := by
  rw [cmean,Fintype.sum_prod_type,Nat.card_prod,Nat.cast_mul,
    mul_comm (Nat.card Ω : ℂ), ← div_div]
  simp only [cmean,div_eq_mul_inv,sum_mul]

theorem avg_equiv (e : Ω ≃ Γ) {f : Ω → ℂ} {g : Γ → ℂ}
    (h : ∀ x, f x = g (e x)) : cmean f = cmean g := by
  rw [cmean,cmean,Nat.card_congr e,Fintype.sum_equiv e f g h]

theorem avg_mul (c : ℂ) (f : Ω → ℂ) :
    cmean (fun x => f x * c) = cmean f * c := by
  rw [cmean,← sum_mul,cmean,div_mul_eq_mul_div]

@[simp] theorem avg_const [Nonempty Ω] (c : ℂ) : cmean (fun _ : Ω => c) = c := by
  have hn : (Nat.card Ω:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [cmean,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  exact mul_div_cancel_left₀ _ hn

theorem avg_norm (f : Ω → ℂ) : ‖cmean f‖ ≤ mean (fun x => ‖f x‖) := by
  rw [mean,cmean,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem avg_bound [Nonempty Ω] {f : Ω → ℂ} {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) :
    ‖cmean f‖ ≤ c := (avg_norm f).trans ((mean_mono h).trans_eq (mean_const c))

theorem avg_conj (f : Ω → ℂ) : cmean (fun i => conj (f i)) = conj (cmean f) := by
  simp [cmean]

theorem avg_pair (f : Γ → ℂ) : ‖cmean f‖^2 =
    (cmean (fun p : Γ × Γ => f p.1 * conj (f p.2))).re := by
  rw [avg_prod (fun u v => f u * conj (f v))]
  simp_rw [cmean_mul,avg_conj,avg_mul]
  rw [← Complex.normSq_eq_norm_sq,Complex.mul_conj,Complex.ofReal_re]

theorem decouple [Nonempty Ω] (f : Ω → Γ → ℂ) :
    ‖cmean (fun x => cmean (f x))‖^2 ≤
      mean (fun p : Γ × Γ =>
        ‖cmean (fun x => f x p.1 * conj (f x p.2))‖) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (avg_norm _) 2).trans ((mean_sq_le _).trans ?_)
  simp_rw [avg_pair,← cmean_re]
  rw [avg_comm (fun x (p : Γ × Γ) => f x p.1 * conj (f x p.2)),cmean_re]
  exact mean_mono fun _ => Complex.re_le_norm _

end Bernoulli.Orbit
