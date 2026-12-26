module

public import Bernoulli.AtomScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moments of symmetric bilinear forms
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mean_sign (x : ℝ) :
    mean (fun b => exp (x * sign b)) ≤ exp (x^2/2) := by
  have he : mean (fun b => exp (x * sign b)) = cosh x := by
    rw [mean,Fintype.sum_bool,Nat.card_eq_fintype_card,Fintype.card_bool,cosh_eq]
    simp [sign,add_comm]
  rw [he]
  exact cosh_le_exp_half_sq _

theorem sign_test (f : I → ℝ) (t : ℝ) :
    mean (fun x : I → Bool => exp (t * ∑ i, f i * sign (x i))) ≤
      exp (t^2/2 * energy f) := by
  simp only [mul_sum,← mul_assoc,exp_sum]
  rw [mean_pi_mul (fun i b => exp (t * f i * sign b)),energy,mul_sum,exp_sum]
  apply prod_le_prod₀ (fun i _ => mean_nonneg fun _ => (exp_pos _).le)
  intro i _
  refine (mean_sign _).trans_eq ?_
  congr 1
  ring

def key (p : I × I) := s(p.1,p.2)

def block (p : Sym2 I) := univ.filter (fun x : I × I => key x = p)

theorem block_le (p : Sym2 I) : #(block p) ≤ 2 := by
  induction p using Sym2.inductionOn with
  | _ i j =>
    have hs : block s(i,j) ⊆ {(i,j),(j,i)} := by
      rintro ⟨a,b⟩ h
      simpa [Prod.mk.injEq] using (Sym2.eq_iff.mp (mem_filter.mp h).2)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

noncomputable def coefficient (x y : I → ℝ) (p : Sym2 I) : ℝ :=
  ∑ ij ∈ block p, x ij.1 * y ij.2

theorem form_expansion (x y : I → ℝ) (B : Sample I) :
    x ⬝ᵥ (mat B *ᵥ y) = ∑ p, coefficient x y p * sign (B p) := by
  let f := fun ij : I × I => x ij.1 * y ij.2 * sign (B (key ij))
  calc
    _ = ∑ ij, f ij := by
      rw [Fintype.sum_prod_type,dotProduct]
      apply sum_congr rfl
      intro i _
      rw [mulVec,dotProduct,mul_sum]
      apply sum_congr rfl
      intro j _
      change x i * (sign (B s(i,j)) * y j) = x i * y j * sign (B s(i,j))
      ring
    _ = _ := by
      rw [← sum_fiberwise univ key]
      apply sum_congr rfl
      intro p _
      rw [coefficient,sum_mul]
      apply sum_congr rfl
      intro ij h
      exact congrArg (fun z => x ij.1 * y ij.2 * sign (B z)) (mem_filter.mp h).2

theorem form_energy (x y : I → ℝ) :
    energy (coefficient x y) ≤ 2 * (energy x * energy y) := by
  let f := fun ij : I × I => x ij.1 * y ij.2
  have he : energy x * energy y = ∑ ij, f ij ^ 2 := by
    simp only [Fintype.sum_prod_type,energy,f,mul_pow,sum_mul,mul_sum]
    rw [sum_comm]
  rw [he,← sum_fiberwise univ key,mul_sum,energy]
  apply sum_le_sum
  intro p _
  have hh := sum_mul_sq_le_sq_mul_sq (block p) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast block_le p)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem form_test (x y : I → ℝ) (t r : ℝ) (ht : 0 < t) :
    prob (fun B => r ≤ x ⬝ᵥ (mat B *ᵥ y)) ≤
      exp (t^2 * (energy x * energy y) - t*r) := by
  simp only [form_expansion]
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  refine (prob_markov _ _ (fun _ => (exp_pos _).le) _ (fun A ha =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha ht.le))).trans ((sign_test _ t).trans ?_)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (form_energy x y) (sq_nonneg t)]

end Bernoulli.Arc
