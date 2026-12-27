module

public import Bernoulli.Losses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging over the second variable and choosing a common sign
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open scoped Classical
variable {J : Type} {S T : Finset J} {P Q : J → Prop} {a b : ℝ}

theorem Mostly.transpose {D : J → J → Prop} (h : ∀ i ∈ S, Mostly b S (D i))
    (hs : 0 < (#S:ℝ)) : ∃ j ∈ S, Mostly b S (fun i => D i j) := by
  have hh := sum_le_sum (s := S) (f := fun i => ∑ j ∈ S, ind (¬ D i j))
    (g := fun _ => b) h
  rw [sum_comm] at hh
  by_contra! hn
  exact hh.not_gt (sum_lt_sum_of_nonempty (pick_mem hs) fun i hi => lt_of_not_ge (hn i hi))

theorem mostly_small {F : J → ℝ} (ha : 0 < a)
    (hf : ∀ i ∈ S, 0 ≤ F i) (hh : ∑ i ∈ S, F i ≤ b*a) :
    Mostly b S (fun i => F i ≤ a) := by
  apply mostly_of_test
  intro T ht hn
  have hs := (sum_le_sum (s := T) (f := fun _ => a) (g := F)
    fun i hi => le_of_not_ge (hn i hi)).trans
      ((sum_le_sum_of_subset_of_nonneg ht fun i hi _ => hf i hi).trans hh)
  rw [sum_const,nsmul_eq_mul] at hs
  exact le_of_mul_le_mul_right hs ha

def Phase (a : ℝ) := a = 1 ∨ a = -1

theorem Phase.mul (ha : Phase a) (hb : Phase b) : Phase (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Phase]

theorem Phase.abs (ha : Phase a) : |a| = 1 := by
  rcases ha with rfl|rfl <;> norm_num

theorem Phase.square (ha : Phase a) : a^2 = 1 := by
  rcases ha with rfl|rfl <;> norm_num

theorem Phase.mul_cancel (ha : Phase a) (x : ℝ) : a * (a * x) = x := by
  rw [←mul_assoc,←sq,ha.square,one_mul]

theorem Phase.opposite (ha : Phase a) (hb : Phase b) (h : a ≠ b) : a = -b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all

theorem phase_of (x : ℝ) : ∃ a, Phase a ∧ x = a * |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
  exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h]; ring⟩

theorem same_phase {D : J → ℝ → Prop} (h : ∀ i ∈ S, ∃ a, Phase a ∧ D i a) :
    ∃ T ⊆ S, (#S:ℝ) / 2 ≤ (#T:ℝ) ∧ ∃ a, Phase a ∧ ∀ i ∈ T, D i a := by
  have hs (i) (hi : i ∈ S) : D i 1 ∨ D i (-1) := by
    obtain ⟨a,ha,hd⟩ := h i hi
    rcases ha with rfl|rfl
    · exact Or.inl hd
    exact Or.inr hd
  obtain ⟨T,ht,he,hd⟩ := majority hs
  refine ⟨T,ht,he,?_⟩
  rcases hd with hd|hd
  · exact ⟨1,Or.inl rfl,hd⟩
  exact ⟨-1,Or.inr rfl,hd⟩

end Bernoulli.Pole
