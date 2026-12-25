module

public import Bernoulli.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact identity with the weighted column count

No loss from choosing the index of the deleted coordinate remains. In order
`n+1` the desired corank-one probability is `(n+1) 2^(-n-1)` times a mean
over matrices of order `n`.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology Finset

/-- Sum over new, nonzero, admissible columns, weighted by the squared
mass of the new coordinate in the normalized kernel vector. -/
noncomputable def weightedCols {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) : ℝ :=
  ∑ x : ι → Bool, ind (Admissible Fresh B x) * colWeight B x

/-- Expected weighted count on a uniform core of order `n`. -/
noncomputable def weightedAvg (n : ℕ) : ℝ :=
  mean (weightedCols (ι := Fin n))

variable {Ω Ω' ι : Type} [Fintype Ω] [Fintype Ω'] [Fintype ι] [DecidableEq ι]

theorem sum_ind_equiv {P : Ω → Prop} {Q : Ω' → Prop}
    (e : Subtype P ≃ Subtype Q) (f : Ω → ℝ) (g : Ω' → ℝ)
    (h : ∀ x : Subtype P, f x.val = g (e x).val) :
    ∑ x, ind (P x) * f x = ∑ y, ind (Q y) * g y := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype P, ← Fintype.sum_subtype_add_sum_subtype Q]
  have h1 : ∀ x : Subtype P, ind (P x.val) = 1 := fun x => ind_of_true x.property
  have h2 : ∀ x : Subtype Q, ind (Q x.val) = 1 := fun x => ind_of_true x.property
  have h3 : ∀ x : {x // ¬P x}, ind (P x.val) = 0 := fun x => ind_of_false x.property
  have h4 : ∀ x : {x // ¬Q x}, ind (Q x.val) = 0 := fun x => ind_of_false x.property
  simp only [h1,h2,h3,h4,one_mul,zero_mul,sum_const_zero,add_zero]
  exact Fintype.sum_equiv e _ _ h

theorem mean_prod (f : Ω → Ω' → ℝ) :
    mean (fun x : Ω × Ω' => f x.1 x.2) = mean (fun x => mean (f x)) := by
  rw [mean, Fintype.sum_prod_type, Nat.card_prod, Nat.cast_mul,
    mul_comm (Nat.card Ω : ℝ), ← div_div]
  simp only [mean, div_eq_mul_inv, sum_mul]

theorem weightedAvg_nonneg (n : ℕ) : 0 ≤ weightedAvg n := by
  apply mean_nonneg
  intro B
  exact sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (colWeight_pos _ _).le

theorem weightedCols_eq (B : Sample ι) :
    ∑ u, pivotWeight (border B u) = weightedCols B := by
  simp only [pivotWeight, FitsFirst, headRow, core_border, row_border, weightedCols]
  exact sum_ind_equiv (fitsEquiv Fresh B) _ _ (fun _ => rfl)

theorem mean_pivotWeight (B : Sample ι) :
    mean (fun u => pivotWeight (border B u)) =
      (1/2 : ℝ)^(Fintype.card ι + 1) * weightedCols B := by
  rw [mean, weightedCols_eq, Nat.card_fun, Nat.card_eq_fintype_card (α := Unit ⊕ ι)]
  simp only [Fintype.card_sum, Fintype.card_unit, add_comm 1 (Fintype.card ι),
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, one_pow, one_div, div_eq_inv_mul]

theorem mean_weightAt {n : ℕ} (i : Fin (n+1)) :
    mean (weightAt i) = (1/2 : ℝ)^(n+1) * weightedAvg n := by
  let E := (relabel (moveFirst i)).trans (borderEquiv (Fin n))
  rw [mean_equiv E (f := weightAt i) (g := fun p => pivotWeight (border p.1 p.2))
    (fun A => by
      change pivotWeight _ = pivotWeight (border (core (relabel (moveFirst i) A))
        (row (Sum.inl ()) (relabel (moveFirst i) A)))
      rw [border_core]),
    mean_prod (fun B u => pivotWeight (border B u))]
  simp_rw [mean_pivotWeight, Fintype.card_fin]
  exact mean_const_mul _ _

theorem simple_weighted_formula (n : ℕ) :
    simpleProb (n+1) = ((n:ℝ)+1) * (1/2 : ℝ)^(n+1) * weightedAvg n := by
  rw [simpleProb, prob_eq_mean]
  simp_rw [← sum_weightAt]
  rw [mean_sum weightAt]
  simp_rw [mean_weightAt]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem main_iff_weighted :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => weightedAvg n / ((n:ℝ)+1)) atTop (𝓝 0) := by
  rw [main_iff_simple, ← tendsto_add_atTop_iff_nat 1]
  have e : (fun n => simpleProb (n+1) / scale (n+1)) =
      (fun n : ℕ => weightedAvg n / ((n:ℝ)+1)) := by
    funext n
    rw [simple_weighted_formula,scale,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [e]

end Bernoulli
