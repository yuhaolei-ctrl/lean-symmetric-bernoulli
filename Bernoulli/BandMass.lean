module

public import Bernoulli.CarryChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of two Laplace sums with counts of low energy frequencies
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

noncomputable def members (V : AddSubgroup (I → ZMod q)) : Finset (I → ZMod q) := by
  classical
  exact univ.filter (· ∈ V)

@[simp] theorem mem_members {V : AddSubgroup (I → ZMod q)} {x : I → ZMod q} :
    x ∈ members V ↔ x ∈ V := by classical simp [members]

theorem members_pos (V : AddSubgroup (I → ZMod q)) :
    0 < (#(members V):ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_members.mpr V.zero_mem⟩)

noncomputable def mass (V : AddSubgroup (I → ZMod q)) (t : ℝ) :=
  ∑ x ∈ members V, exp (-(t * cost x))

noncomputable def Z (V : AddSubgroup (I → ZMod q)) (t : ℝ) :=
  mass V t / #(members V)

variable {V : AddSubgroup (I → ZMod q)} {R t u : ℝ}

theorem mass_pos (V : AddSubgroup (I → ZMod q)) (t : ℝ) : 0 < mass V t :=
  sum_pos (fun _ _ => exp_pos _) ⟨0,mem_members.mpr V.zero_mem⟩

theorem Z_pos (V : AddSubgroup (I → ZMod q)) (t : ℝ) : 0 < Z V t :=
  div_pos (mass_pos _ _) (members_pos _)

theorem Z_anti (V : AddSubgroup (I → ZMod q)) : Antitone (Z V) := by
  intro t u h
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right h (cost_nonneg _)))) (members_pos V).le

theorem band_le_mass (V : AddSubgroup (I → ZMod q)) (R : ℝ) (ht : 0 ≤ t) :
    (#(band V R):ℝ) ≤ mass V t * exp (t*R) := by
  have hs : band V R ⊆ members V := fun _ h => mem_members.mpr (mem_band.mp h).1
  apply le_of_mul_le_mul_right _ (exp_pos (-(t*R)))
  rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun x => exp (-(t * cost x))) hs
    fun _ _ _ => (exp_pos _).le)
  exact sum_le_sum fun x h => exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (mem_band.mp h).2 ht))

theorem mass_le_band (V : AddSubgroup (I → ZMod q)) (R : ℝ) (ht : 0 ≤ t) (hu : u ≤ t) :
    mass V t ≤ #(band V R) + mass V u * exp (-((t-u)*R)) := by
  classical
  have he : (members V).filter (fun x => cost x ≤ R) = band V R := by
    ext
    simp
  unfold mass
  rw [← he,← sum_filter_add_sum_filter_not (members V) (fun x => cost x ≤ R)
    (fun x => exp (-(t * cost x))), sum_mul]
  apply add_le_add
  · exact (sum_le_sum (fun i _ => exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht (cost_nonneg i))))).trans_eq (by simp)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (f := fun x => exp (-(u * cost x)) * exp (-((t-u)*R))) (filter_subset (fun x => ¬ cost x ≤ R) (members V))
      fun _ _ _ => by positivity)
    apply sum_le_sum
    intro x hx
    rw [← exp_add,exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (sub_nonneg.mpr (not_le.mp (mem_filter.mp hx).2).le)]

end Bernoulli.Spectrum
