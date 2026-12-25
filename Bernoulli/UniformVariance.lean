module

public import Bernoulli.FlatLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A centered collision bound by partial resampling

Subtracting the exact uniform contribution before taking a square root
preserves the leading term. The test event is allowed to depend on
the variables held fixed.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {Ω Γ G : Type} [Fintype Ω] [Fintype Γ] [Fintype G]

theorem mean_sub (f g : Ω → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  rw [mean,sum_sub_distrib,sub_div,mean,mean]

theorem mean_div (f : Ω → ℝ) (c : ℝ) :
    mean (fun x => f x / c) = mean f / c := by
  simp only [div_eq_mul_inv,mean_mul_const]

theorem prob_const_and (P : Prop) (Q : Ω → Prop) :
    prob (fun x => P ∧ Q x) = ind P * prob Q := by
  simp only [prob_eq_mean,ind_and,mean_const_mul]

variable [Nonempty Γ] [Nonempty G]

theorem atom_variance (f : Γ → G) (a : G) :
    (atom f a - 1 / (Nat.card G : ℝ))^2 ≤ collision f - 1 / (Nat.card G : ℝ) := by
  have he : ∀ x, f x ∈ (univ : Finset G) := fun _ => mem_univ _
  refine le_trans (single_le_sum (s := univ) (f := fun b => (atom f b - 1 / (Nat.card G : ℝ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)) ?_
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    atom_sum_eq_one f he,sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card]
  rw [collision,agree_eq_sum f f he]
  simp_rw [sq]
  have h : (0:ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  field_simp
  linarith

theorem atom_event_variance (E : Prop) (f : Γ → G) (a : G) :
    (prob (fun u => E ∧ f u = a) - ind E / (Nat.card G : ℝ))^2 ≤
      prob (fun p : Γ × Γ => E ∧ f p.1 = f p.2) - ind E / (Nat.card G : ℝ) := by
  rw [prob_const_and,prob_const_and]
  by_cases h : E
  · rw [ind_of_true h,one_mul,one_mul]
    exact atom_variance f a
  · simp [h]

variable [Nonempty Ω]

theorem centered_decouple (E : Ω → Prop) (f : Ω → Γ → G) (a : G) :
    (prob (fun p : Ω × Γ => E p.1 ∧ f p.1 p.2 = a) - prob E / (Nat.card G : ℝ))^2 ≤
      mean (fun t : Γ × Γ => prob (fun x => E x ∧ f x t.1 = f x t.2)) -
        prob E / (Nat.card G : ℝ) := by
  rw [prob_prod (fun x u => E x ∧ f x u = a),prob_eq_mean E,← mean_div,← mean_sub]
  refine (mean_sq_le _).trans ((mean_mono fun x => atom_event_variance (E x) (f x) a).trans_eq ?_)
  rw [mean_sub]
  congr 1
  simp only [prob_eq_mean]
  exact mean_comm (fun x (t : Γ × Γ) => ind (E x ∧ f x t.1 = f x t.2))

theorem centered_decouple_bound (E : Ω → Prop) (f : Ω → Γ → G) (a : G)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u v, u ≠ v → prob (fun x => E x ∧ f x u = f x v) ≤
      prob E / (Nat.card G : ℝ) + c) :
    (prob (fun p : Ω × Γ => E p.1 ∧ f p.1 p.2 = a) - prob E / (Nat.card G : ℝ))^2 ≤
      1 / (Nat.card Γ : ℝ) + c := by
  refine (centered_decouple E f a).trans ?_
  rw [← prob_diagonal,prob_eq_mean (fun p : Γ × Γ => p.1 = p.2),
    ← mean_const (Ω := Γ × Γ) c,← mean_add,← mean_const (Ω := Γ × Γ)
      (prob E / (Nat.card G : ℝ)),← mean_sub]
  refine mean_mono ?_
  rintro ⟨u,v⟩
  by_cases he : u = v
  · rw [ind_of_true he]
    exact (sub_le_self _ (div_nonneg (prob_nonneg _) (by positivity))).trans
      ((prob_le_one _).trans (le_add_of_nonneg_right hc))
  · rw [ind_of_false he,zero_add,sub_le_iff_le_add',add_comm]
    exact (h u v he).trans_eq (add_comm _ _)

end Bernoulli
