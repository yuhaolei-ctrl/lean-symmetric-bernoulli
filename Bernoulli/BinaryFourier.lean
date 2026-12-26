module

public import Bernoulli.CommonMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared binary Fourier transforms and their exact expansions
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open ZMod

variable {q : ℕ} [NeZero q] {I : Type}

noncomputable def half (x : ZMod q) : ℂ := (1 + stdAddChar x)/2

theorem half_bound (x : ZMod q) : ‖half x‖ ≤ 1 := by
  rw [half,norm_div,Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_
  simpa [char_norm,show (1:ℝ)+1=2 from one_add_one_eq_two] using
    norm_add_le (1:ℂ) (stdAddChar x)

theorem half_square (x : ZMod q) :
    ‖half x‖^2 = 1 - ‖1-stdAddChar x‖^2/4 := by
  rw [half,norm_div,Complex.norm_ofNat,div_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith only [char_pyth x]

noncomputable def fan (S : Finset I) (y : I → ZMod q) : ℂ :=
  ∏ i ∈ S, half (y i)

theorem fan_sub {S J : Finset I} (h : S ⊆ J) (y : I → ZMod q) : ‖fan J y‖ ≤ ‖fan S y‖ := by
  rw [fan,fan,norm_prod,norm_prod]
  exact prod_le_prod_of_subset_of_le_one₀ h (fun _ _ => norm_nonneg _) fun _ _ _ => half_bound _

theorem fan_le (S : Finset I) (y : I → ZMod q) : ‖fan S y‖ ≤ 1 := by
  simpa [fan] using fan_sub (empty_subset S) y

theorem fan_sum (S : Finset I) (y : I → ZMod q) :
    fan S y = (∑ a ∈ S.powerset, stdAddChar (∑ i ∈ a, y i))/2^#S := by
  simp only [fan,half,prod_div_distrib,prod_one_add,prod_const,char_sum]

theorem square_sum (S : Finset I) (y : I → ZMod q) :
    ((‖fan S y‖^2:ℝ):ℂ) =
      (∑ a ∈ S.powerset, ∑ b ∈ S.powerset, stdAddChar ((∑ i ∈ a, y i) - ∑ i ∈ b, y i))
        / (2^#S)^2 := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,fan_sum,map_div₀,map_pow,
    map_ofNat,map_sum,div_mul_div_comm,sq (2^#S:ℂ),sum_mul]
  simp only [mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,char_neg_conj]

theorem cmean_sum (S : Finset I) {Ω : Type} [Fintype Ω] (f : I → Ω → ℂ) :
    cmean (fun x => ∑ a ∈ S, f a x) = ∑ a ∈ S, cmean (f a) := by
  simp only [cmean,← sum_div]
  rw [sum_comm]

theorem cmean_div {Ω : Type} [Fintype Ω] (f : Ω → ℂ) (c : ℂ) :
    cmean (fun x => f x / c) = cmean f / c := by
  simp only [cmean,← sum_div]
  ring

end Bernoulli.Cube
