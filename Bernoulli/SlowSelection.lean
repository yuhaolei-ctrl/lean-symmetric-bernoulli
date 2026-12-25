module

public import Bernoulli.SlowAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a small set with a common alphabet of frequent values
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

variable {D : Type} [Fintype D] [DecidableEq D]
variable [DecidableEq I] {d : ℕ} [NeZero d]

theorem multiplier_lower {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1/4)) (x : ZMod q) :
    exp (-(2*t*loss x)) ≤ multiplier t x := by
  let a := t * loss x
  have ha : 0 ≤ a := mul_nonneg h.1 (loss_nonneg _)
  have hb : a ≤ 1/2 := (mul_le_mul h.2 (loss_le x) (loss_nonneg _) (by norm_num)).trans
    (by norm_num)
  change exp (-(2*t*loss x)) ≤ 1-a
  rw [mul_assoc,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  change 1 ≤ (1-a) * exp (2*a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*a)) (by linarith))
  nlinarith only [ha,hb]

theorem chance_lower (hd : 4 ≤ d) (v : I → D → ZMod q) (S : Finset I) :
    Z (space v) (2/d) ≤ chance d v S 0 := by
  rw [Z_mean,return_formula]
  apply mean_mono
  intro u
  have h : 1/(d:ℝ) ∈ Set.Icc (0:ℝ) (1/4) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)⟩
  rw [cost,mul_sum,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
  intro i _
  by_cases hi : i ∈ S
  · simp only [mask,hi,ite_true]
    simpa only [← mul_div_assoc,mul_one] using multiplier_lower h (freq v u i)
  have hp : 0 ≤ 2/(d:ℝ) * loss (freq v u i) := mul_nonneg (by positivity) (loss_nonneg _)
  simpa [mask,hi,multiplier] using exp_le_one_iff.mpr (neg_nonpos.mpr hp)

theorem chance_insert (v : I → D → ZMod q) {S : Finset I} {i : I} (hi : i ∉ S) :
    d * chance d v (insert i S) 0 + chance d v S 0 =
      d * chance d v S 0 + chance d v S (v i) := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [return_formula,return_formula,chance_formula,← mean_const_mul,← mean_const_mul,
    ← mean_add,← mean_add]
  congr 1
  funext u
  rw [wave_insert _ hi,multiplier]
  field_simp
  ring

theorem choose_slow (hd : 4 ≤ d) (v : I → D → ZMod q) {s : ℝ}
    (hs : 1 ≤ Z (space v) (2/d) * exp s) :
    ∃ S : Finset I, (#S:ℝ) ≤ 2*d*s ∧
      ∀ i ∉ S, chance d v S 0 ≤ 2 * chance d v S (v i) := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let f := fun S => chance d v S 0 * exp ((#S:ℝ)/(2*d))
  obtain ⟨S,_,hm⟩ := exists_min_image univ f univ_nonempty
  refine ⟨S,?_,?_⟩
  · have h := (mul_le_mul_of_nonneg_right (chance_lower hd v S) (exp_pos _).le).trans
      (hm ∅ (mem_univ _))
    have ht : f ∅ ≤ 1 := by
      simp only [f,card_empty,Nat.cast_zero,zero_div,exp_zero,mul_one]
      exact prob_le_one _
    have he := (mul_le_mul_iff_right₀ (Z_pos _ _)).mp (h.trans (ht.trans hs))
    rw [exp_le_exp,div_le_iff₀ (by positivity)] at he
    rwa [mul_comm (2*(d:ℝ))]
  · intro i hi
    have h := hm (insert i S) (mem_univ _)
    simp only [f,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_div,exp_add] at h
    have hu : chance d v S 0 * exp (-(1/(2*d:ℝ))) ≤ chance d v (insert i S) 0 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      apply le_of_mul_le_mul_left _ (exp_pos ((#S:ℝ)/(2*d)))
      linarith only [h]
    have hl := (mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/(2*d:ℝ))))
      (show 0 ≤ chance d v S 0 from prob_nonneg _)).trans hu
    have he := mul_le_mul_of_nonneg_left hl hd'.le
    have hh : (d:ℝ) * (chance d v S 0 * (-(1/(2*d:ℝ))+1)) =
        d * chance d v S 0 - chance d v S 0 / 2 := by field_simp; ring
    rw [hh] at he
    linarith only [he,chance_insert (d := d) v hi]

end Bernoulli.Spectrum
