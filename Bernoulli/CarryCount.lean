module

public import Bernoulli.CarryTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting sparse carry records by an exponential weight
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

noncomputable def weight (w : ℝ) (x : ℤ) : ℝ := if x = 0 then 1 else exp (-w)

theorem weight_pos (w : ℝ) (x : ℤ) : 0 < weight w x := by
  unfold weight
  split <;> positivity

theorem weight_total (q : ℕ) (w : ℝ) :
    ∑ z ∈ ({0,(q:ℤ),-(q:ℤ)} : Finset ℤ), weight w z ≤ exp (2 * exp (-w)) := by
  by_cases h : q = 0
  · subst q
    simpa [weight] using one_le_exp (by positivity : 0 ≤ 2 * exp (-w))
  have hq : (0:ℤ) < q := by omega
  rw [sum_insert (by simp [h,eq_comm]),sum_insert (by rw [mem_singleton]; omega),sum_singleton]
  simp only [weight,ite_true,Int.natCast_eq_zero,h,neg_eq_zero,ite_false]
  linarith only [add_one_le_exp (2 * exp (-w))]

theorem weight_loss (x : ZMod q) {w : ℝ} (hw : 0 ≤ w) :
    exp (-(w * loss x)) ≤ weight w (carry x) := by
  unfold weight
  split
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw (loss_nonneg _)))
  · rename_i hx
    exact exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right hw (loss_large hx)))

noncomputable def cost (x : I → ZMod q) : ℝ := ∑ i, loss (x i)

variable {m : ℕ} {w R : ℝ}

theorem track_weight (x : I → ZMod q) (hw : 0 ≤ w)
    (hx : ∀ j : Fin m, cost ((2^j.val:ℕ) • x) ≤ R) :
    exp (-(m*w*R)) ≤ ∏ j : Fin m, ∏ i, weight w (track m x j i) := by
  calc
    _ = ∏ _ : Fin m, exp (-(w*R)) := by
      rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
      intro j _
      have he := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hx j) hw))
      rw [cost,mul_sum,← sum_neg_distrib,exp_sum] at he
      exact he.trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ =>
        weight_loss _ hw)

theorem track_count [DecidableEq I] {B : Sample I} (hm : Fintype.card I < 2^m)
    (hB : ¬BitSingular B) (hw : 0 ≤ w) (T : Finset (I → ZMod q))
    (hb : ∀ x ∈ T, binary (ZMod q) B *ᵥ x = 0)
    (hx : ∀ x ∈ T, ∀ j : Fin m, cost ((2^j.val:ℕ) • x) ≤ R) :
    (#T:ℝ) ≤ exp ((m:ℝ) * (2 * Fintype.card I * exp (-w) + w * R)) := by
  classical
  let s : Finset ℤ := {0,(q:ℤ),-(q:ℤ)}
  let S := Fintype.piFinset (fun _ : I => s)
  let U := Fintype.piFinset (fun _ : Fin m => S)
  let f := fun y : I → ℤ => ∏ i, weight w (y i)
  let F := fun y : Fin m → I → ℤ => ∏ j, f (y j)
  have hh : T.image (track m) ⊆ U := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mpr fun i =>
      carry_range _
  have hi : Set.InjOn (track m) T := fun _ ha _ hb' he =>
    decode hm hB (hb _ ha) (hb _ hb') he
  apply le_of_mul_le_mul_right _ (exp_pos (-(m*w*R)))
  calc
    _ = ∑ _x ∈ T, exp (-(m*w*R)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ T, F (track m x) := sum_le_sum fun i h => track_weight i hw (hx i h)
    _ = ∑ y ∈ T.image (track m), F y := (sum_image hi).symm
    _ ≤ ∑ y ∈ U, F y := sum_le_sum_of_subset_of_nonneg hh fun _ _ _ =>
      prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => (weight_pos _ _).le))
    _ = ((∑ x ∈ s, weight w x)^Fintype.card I)^m := by
      have he := prod_univ_sum (fun _ : I => s) (fun _ => weight w)
      have hg := prod_univ_sum (fun _ : Fin m => S) (fun _ => f)
      rw [prod_const,card_univ] at he
      rw [prod_const,card_univ,Fintype.card_fin] at hg
      rw [← hg,he]
    _ ≤ (exp (2 * exp (-w))^Fintype.card I)^m :=
      pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun _ _ => (weight_pos _ _).le) _)
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => (weight_pos _ _).le) (weight_total q w) _) _
    _ = _ := by
      rw [← exp_add,← Real.exp_nat_mul,← Real.exp_nat_mul]
      congr 1
      ring

end Bernoulli.Spectrum
