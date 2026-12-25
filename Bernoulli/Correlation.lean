module

public import Bernoulli.Collision
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the alphabet of almost periods

If translating a finite histogram by every element of a set changes its
squared distance only slightly, iterated sumsets still have large
correlation. Total mass and one-dimensional sumset growth give a bound
independent of the range of the original histogram.
-/

@[expose] public section

namespace Bernoulli

open Finset
open scoped Pointwise

variable {Ω G : Type} [Fintype Ω] [AddCommGroup G]

/-- Correlation with a translate. -/
noncomputable def corr (f : Ω → G) (t : G) : ℝ :=
  agree f (fun x => f x + t)

theorem corr_eq_atom (f : Ω → G) (t : G) :
    corr f t = atom (fun x : Ω × Ω => f x.1 - f x.2) t := by
  apply prob_congr
  intro p
  rw [sub_eq_iff_eq_add,add_comm t]

@[simp] theorem corr_zero (f : Ω → G) : corr f 0 = collision f := by
  simp [corr,collision]

theorem corr_neg (f : Ω → G) (t : G) : corr f (-t) = corr f t := by
  unfold corr agree
  apply prob_equiv (Equiv.prodComm Ω Ω)
  intro p
  change f p.1 = f p.2 + -t ↔ f p.2 = f p.1 + t
  rw [← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]

theorem collision_shift (f : Ω → G) (t : G) :
    collision (fun x => f x + t) = collision f := by
  exact prob_congr fun _ => add_left_inj _

theorem corr_triangle (f : Ω → G) (s t : G) :
    collision f - corr f (s+t) ≤
      2 * (collision f - corr f s) + 2 * (collision f - corr f t) := by
  have h := three_histograms f (fun x => f x + s) (fun x => f x + (s+t))
  have he : agree (fun x => f x + s) (fun x => f x + (s+t)) = corr f t := by
    apply prob_congr
    intro p
    dsimp only
    rw [add_comm s t,← add_assoc,add_left_inj]
  rw [collision_shift,collision_shift,he] at h
  change 0 ≤ collision f + 4 * collision f + collision f - 4 * corr f s -
    4 * corr f t + 2 * corr f (s+t) at h
  linarith only [h]

variable [IsAddTorsionFree G]

theorem corr_growth (f : Ω → G) {S : Finset G} (hS : 2 ≤ #S) {d : ℝ}
    (hs : ∀ t ∈ S, collision f - corr f t ≤ d) (k : ℕ) :
    ∃ D : Finset G, 2^k * (#S - 1) + 1 ≤ #D ∧
      ∀ t ∈ D, collision f - corr f t ≤ 4^k * d := by
  classical
  induction k with
  | zero => exact ⟨S, by simp only [pow_zero,one_mul]; omega, by simpa using hs⟩
  | succ k ih =>
    obtain ⟨D,hD,h⟩ := ih
    have hne : D.Nonempty := card_pos.mp (by omega)
    refine ⟨D+D,?_,?_⟩
    · have hl := cauchy_davenport_of_isAddTorsionFree hne hne
      rw [pow_succ, mul_right_comm _ 2]
      omega
    · intro t ht
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
      have e := corr_triangle f a b
      rw [pow_succ]
      linarith only [e,h a ha,h b hb]

/-- If there are at least two almost periods, their number times the
collision probability is small. -/
theorem corr_alphabet [Nonempty Ω] (f : Ω → G) {S : Finset G} (hS : 2 ≤ #S)
    {d : ℝ} (hs : ∀ t ∈ S, collision f - corr f t ≤ d) (k : ℕ)
    (hk : 4^k * d ≤ collision f / 2) :
    (#S : ℝ) * collision f ≤ 4 / 2^k := by
  obtain ⟨D,hD,h⟩ := corr_growth f hS hs k
  have ha : (#D : ℝ) * (collision f / 2) ≤ 1 := by
    calc
      _ = ∑ _t ∈ D, collision f / 2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ D, corr f t := by
        apply sum_le_sum
        intro t ht
        linarith only [h t ht, hk]
      _ ≤ 1 := by simp_rw [corr_eq_atom]; exact atom_sum_le_one _ _
  have hn : 2^k * #S ≤ 2 * #D := by
    calc
      _ ≤ 2^k * (2 * (#S - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2^k * (#S - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (by omega)
  have hr : (2:ℝ)^k * (#S:ℝ) ≤ 2 * (#D:ℝ) := by exact_mod_cast hn
  have hp := mul_le_mul_of_nonneg_right hr (collision_nonneg f)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ha,hp]

end Bernoulli
