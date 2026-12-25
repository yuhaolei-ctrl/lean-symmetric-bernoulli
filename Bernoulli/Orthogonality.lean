module

public import Bernoulli.Quotient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Fourier orthogonality with uniform averages
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod

variable {Ω Ω' ι : Type} [Fintype Ω] [Fintype Ω'] [Fintype ι]

theorem mean_comm (f : Ω → Ω' → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

noncomputable def cmean (f : Ω → ℂ) : ℂ :=
  (∑ x, f x) / (Nat.card Ω : ℂ)

theorem cmean_real (f : Ω → ℝ) :
    cmean (fun x => (f x : ℂ)) = (mean f : ℂ) := by
  simp [cmean,mean]

theorem cmean_re (f : Ω → ℂ) :
    (cmean f).re = mean (fun x => (f x).re) := by
  rw [cmean,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  rfl

theorem cmean_mul (c : ℂ) (f : Ω → ℂ) :
    cmean (fun x => c * f x) = c * cmean f := by
  rw [cmean,← mul_sum,cmean,mul_div_assoc]

theorem cmean_pi [DecidableEq ι] (f : ι → Ω → ℂ) :
    cmean (fun x : ι → Ω => ∏ i, f i (x i)) = ∏ i, cmean (f i) := by
  classical
  simp only [cmean,Nat.card_pi,Nat.cast_prod,prod_div_distrib]
  rw [prod_univ_sum,Fintype.piFinset_univ]

variable {q : ℕ} [NeZero q]

omit [Fintype ι] in
theorem char_sum (s : Finset ι) (x : ι → ZMod q) :
    stdAddChar (∑ i ∈ s, x i) = ∏ i ∈ s, stdAddChar (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

theorem char_mean (x : ZMod q) :
    cmean (fun y : ZMod q => stdAddChar (y*x)) = (ind (x = 0) : ℂ) := by
  have h : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [cmean,AddChar.sum_mulShift x (isPrimitive_stdAddChar q),Nat.card_eq_fintype_card,ZMod.card]
  by_cases hx : x = 0 <;> simp [hx,h]

theorem ind_all (P : ι → Prop) : (∏ i, ind (P i)) = ind (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [ind_of_false h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ind_of_false hi)

variable [DecidableEq ι]

theorem vector_char_mean (x : ι → ZMod q) :
    cmean (fun v : ι → ZMod q => stdAddChar (v ⬝ᵥ x)) = (ind (x = 0) : ℂ) := by
  simp only [dotProduct,char_sum]
  rw [cmean_pi (fun i y => stdAddChar (y*x i))]
  simp_rw [char_mean,← Complex.ofReal_prod,ind_all]
  rw [show (∀ i, x i = 0) = (x = 0) by simp only [funext_iff,Pi.zero_apply]]

theorem vector_char_mean_re (x : ι → ZMod q) :
    mean (fun v : ι → ZMod q => (stdAddChar (v ⬝ᵥ x)).re) = ind (x = 0) := by
  rw [← cmean_re (fun v => stdAddChar (v ⬝ᵥ x)),vector_char_mean,Complex.ofReal_re]

end Bernoulli
