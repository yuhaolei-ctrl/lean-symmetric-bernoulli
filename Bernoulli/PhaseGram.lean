module

public import Bernoulli.SmallPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A second moment bound for a finite family of phases
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open ZMod

variable {Ω D : Type} [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D]
variable {q : ℕ} [NeZero q]

omit [Nonempty Ω] [Nonempty D] in
theorem phase_gram (f : D → Ω → ZMod q) :
    mean (fun x => ‖∑ i, stdAddChar (f i x)‖^2) =
      ∑ i, ∑ j, (cmean (fun x => stdAddChar (f i x - f j x))).re := by
  have h (x : Ω) : (‖∑ i, stdAddChar (f i x)‖^2:ℝ) =
      ∑ i, ∑ j, (stdAddChar (f i x - f j x)).re := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
      map_sum,sum_mul,Complex.re_sum]
    simp only [mul_sum,Complex.re_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,char_neg_conj]
  simp_rw [h,cmean_re]
  rw [mean_sum (fun i x => ∑ j, (stdAddChar (f i x - f j x)).re)]
  apply sum_congr rfl
  intro i _
  exact mean_sum (fun j x => (stdAddChar (f i x - f j x)).re)

omit [Nonempty Ω] [Nonempty D] in
theorem phase_point (z : D → ZMod q) (h : ∀ i, gap (z i) ≤ 1/2) :
    ((Fintype.card D:ℝ)/2)^2 ≤ ‖∑ i, stdAddChar (z i)‖^2 := by
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have ht (i) (_ : i ∈ univ) : (1:ℝ)/2 ≤ (stdAddChar (z i)).re := by
    have he := (Complex.re_le_norm (1-stdAddChar (z i))).trans (h i)
    rw [Complex.sub_re,Complex.one_re] at he
    linarith only [he]
  simpa [div_eq_mul_inv] using sum_le_sum ht

theorem phase_prob (f : D → Ω → ZMod q)
    (h : ∀ i j, i ≠ j →
      ‖cmean (fun x => stdAddChar (f i x - f j x))‖ ≤ 1 / (Fintype.card D:ℝ)) :
    prob (fun x => ∀ i, gap (f i x) ≤ 1/2) ≤ 8 / (Fintype.card D:ℝ) := by
  classical
  have hd : (0:ℝ)<Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  let g := fun i j => (cmean (fun x => stdAddChar (f i x - f j x))).re
  have he (i) (_ : i ∈ univ) : ∑ j, g i j ≤ 2 := by
    have ht (j) (_ : j ∈ univ) :
        g i j ≤ (if i = j then 1 else 0) + 1/(Fintype.card D:ℝ) := by
      by_cases hij : i = j
      · subst j
        have h0 : g i i = 1 := by
          unfold g
          simp [cmean_re,mean_const]
        rw [h0,ite_eq_left rfl]
        exact le_add_of_nonneg_right (by positivity)
      rw [ite_eq_right hij,zero_add]
      exact (Complex.re_le_norm _).trans (h i j hij)
    refine (sum_le_sum ht).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self hd.ne']
    norm_num
  have hh := prob_markov (fun x => ∀ i, gap (f i x) ≤ 1/2)
    (fun x => ‖∑ i, stdAddChar (f i x)‖^2) (fun _ => sq_nonneg _)
    (((Fintype.card D:ℝ)/2)^2) (fun x hx => phase_point (fun i => f i x) hx)
  rw [phase_gram] at hh
  have ht := hh.trans (sum_le_sum he)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<((Fintype.card D:ℝ)/2)^2 by positivity)
  exact ht.trans (by field_simp; norm_num)

end Bernoulli.Cube
