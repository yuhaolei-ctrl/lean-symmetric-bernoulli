module

public import Bernoulli.GridRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic growth of the number of lattices
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Sum

variable {L : Parity.Grid (Unit ⊕ I)}

variable {E : Mat (Unit ⊕ I)} {a x : I → ℤ} {d : ℤ}

theorem layers_le [NeZero t] : layers A h t x d ≤ count A h * (t:ℝ)^Fintype.card I := by
  refine (sum_le_sum (fun (G : Family A h) (_ : G ∈ univ) =>
    (lifts_le (x := x) (d := d) (t := t) G.property.chart).trans
      (sum_le_sum (fun _ _ => ind_le _)))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fun,ZMod.card,nsmul_eq_mul,mul_one,
    Nat.cast_pow,count]

theorem diag_bounds {e : ℕ × ℕ} (he : e ∈ m.divisorsAntidiagonal) :
    0 < e.1 ∧ 0 < e.2 ∧ e.1 ≤ m ∧ e.2 ≤ m ∧ e.1 * e.2 = m := by
  obtain ⟨eq,hn⟩ := Nat.mem_divisorsAntidiagonal.mp he
  subst m
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  exact ⟨Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb),
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha),rfl⟩

theorem diag_card (m : ℕ) : m.divisorsAntidiagonal.card ≤ m := by
  have hi : Set.InjOn Prod.fst (m.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
    change a = c at e
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (diag_bounds ha).1
      ((diag_bounds ha).2.2.2.2.trans (diag_bounds hc).2.2.2.2.symm))
  have hs : m.divisorsAntidiagonal.image Prod.fst ⊆ Icc 1 m := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨(diag_bounds he).1,(diag_bounds he).2.2.1⟩
  rw [← card_image_of_injOn hi]
  simpa using card_le_card hs

theorem grow_count (hc : ∀ k, 0 < k → count A k ≤ (k:ℝ)^(2*Fintype.card I)) (x : I → ℤ) (d : ℤ)
    (hm : 0 < m) : count (augment A x d) m ≤ (m:ℝ)^(2*(Fintype.card I+1)) := by
  refine (count_rec A x d m).trans ?_
  have he (e : ℕ × ℕ) (h : e ∈ m.divisorsAntidiagonal) :
      layers A e.1 e.2 x d ≤ (m:ℝ)^(2*Fintype.card I) := by
    obtain ⟨ha,hb,_,_,eq⟩ := diag_bounds h
    let : NeZero e.2 := ⟨hb.ne'⟩
    rw [← eq,Nat.cast_mul,mul_pow]
    exact layers_le.trans (mul_le_mul (hc _ ha)
      (pow_le_pow_right₀ (by exact_mod_cast hb : (1:ℝ) ≤ e.2) (by omega))
      (by positivity) (by positivity))
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.mul_add,pow_add,mul_comm]
  have hx : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (diag_card m)).trans
    (le_self_pow₀ hx (by decide))) (by positivity)

end Bernoulli.Frame
