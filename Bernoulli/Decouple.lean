module

public import Bernoulli.Reduction
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Comparing two independent choices in one block of variables
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {Ω Γ G : Type} [Fintype Ω] [Fintype Γ]

theorem atom_sq_le (f : Ω → G) (a : G) : atom f a ^ 2 ≤ collision f := by
  rw [sq,atom,← prob_rectangle]
  exact prob_mono fun _ h => h.1.trans h.2.symm

theorem mean_sq_le [Nonempty Ω] (f : Ω → ℝ) :
    mean f ^ 2 ≤ mean (fun x => f x ^ 2) := by
  have h : 0 < (Nat.card Ω : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [mean,mean,div_pow]
  field_simp
  simpa only [card_univ,← Nat.card_eq_fintype_card,mul_comm] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := f)

theorem prob_swap (P : Ω → Γ → Prop) :
    prob (fun p : Ω × Γ => P p.1 p.2) = prob (fun p : Γ × Ω => P p.2 p.1) :=
  prob_equiv (Equiv.prodComm _ _) (fun _ => Iff.rfl)

theorem prob_decouple [Nonempty Ω] (P : Ω → Γ → Prop) :
    prob (fun p : Ω × Γ => P p.1 p.2) ^ 2 ≤
      mean (fun t : Γ × Γ => prob fun x => P x t.1 ∧ P x t.2) := by
  rw [prob_prod P]
  refine (mean_sq_le (fun x => prob (P x))).trans_eq ?_
  simp only [sq,← prob_rectangle]
  simp only [prob_eq_mean]
  exact mean_comm (fun x (t : Γ × Γ) => ind (P x t.1 ∧ P x t.2))

theorem prob_slice [Nonempty Γ] (P : Ω → Γ → Prop) (y : Γ) :
    prob (fun x => P x y) ≤ (Nat.card Γ : ℝ) * prob (fun p : Ω × Γ => P p.1 p.2) := by
  rw [prob_swap P,prob_prod (fun v x => P x v),mean,
    mul_div_cancel₀ _ (show (Nat.card Γ : ℝ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')]
  exact single_le_sum (f := fun v => prob (fun x => P x v))
    (fun _ _ => prob_nonneg _) (mem_univ y)

theorem prob_fixed (x : Γ) : prob (fun y => x = y) = 1 / (Nat.card Γ : ℝ) := by
  classical
  rw [prob_eq_filter]
  have he : univ.filter (fun y => x = y) = {x} := by ext; simp [eq_comm]
  simp [he]

theorem prob_diagonal [Nonempty Γ] :
    prob (fun p : Γ × Γ => p.1 = p.2) = 1 / (Nat.card Γ : ℝ) := by
  rw [prob_prod (fun x y => x = y)]
  simp only [prob_fixed,mean_const]

theorem prob_decouple_bound [Nonempty Ω] [Nonempty Γ] (P : Ω → Γ → Prop) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ u v, u ≠ v → prob (fun x => P x u ∧ P x v) ≤ c) :
    prob (fun p : Ω × Γ => P p.1 p.2) ^ 2 ≤ 1 / (Nat.card Γ : ℝ) + c := by
  refine (prob_decouple P).trans ?_
  rw [← prob_diagonal,prob_eq_mean,← mean_const (Ω := Γ × Γ) c,← mean_add]
  apply mean_mono
  rintro ⟨u,v⟩
  by_cases he : u = v
  · simp only [he,ind,ite_true]
    exact (prob_le_one _).trans (le_add_of_nonneg_right hc)
  · exact (h u v he).trans (le_add_of_nonneg_left (ind_nonneg _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m : ℕ} [Fact q.Prime]

theorem atom_le_of_not_rich {v : ι → ZMod q} (h : ¬Rich m v) (a : ZMod q) :
    atom (walk v univ) a ≤ (1/2:ℝ)^m := by
  have hc := (atom_sq_le (walk v univ) a).trans (not_le.mp h).le
  rw [mul_comm 2 m,pow_mul] at hc
  exact le_of_sq_le_sq hc (by positivity)

end Bernoulli
