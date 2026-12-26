module

public import Bernoulli.TwoKeys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the remaining alphabet at the refined scale
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b m k n l u : ℕ}

variable {S : Finset ι} {L : Key ι}

theorem allowed_zero (b : ℕ) (w : ι → ℤ) (L : Key ι) : Allowed b w L 0 := by
  refine ⟨near_zero _,fun _ => ?_⟩
  rw [Fine,corr_zero,sub_self]
  exact div_nonneg (collision_nonneg _) (by positivity)

theorem key_size (w : ι → ℤ) (D : Finset ℤ) (hc : 2 ≤ #D)
    (hd : ∀ t ∈ D, Allowed b w L t) :
    (#D:ℝ) * collision (walk w L.2) ≤ 4/2^b := by
  rcases le_or_gt (collision (walk w L.2)) (collision (walk w L.1)/2^b) with h|h
  · have he := corr_alphabet (walk w L.1) hc (d := collision (walk w L.1)/33554432)
      (fun t ht => (hd t ht).1) 0 (by norm_num; linarith [collision_nonneg (walk w L.1)])
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc]
    simpa using div_le_div_of_nonneg_right he (show (0:ℝ) ≤ 2^b by positivity)
  apply corr_alphabet _ hc (d := collision (walk w L.2)/(2*4^b))
    (fun t ht => (hd t ht).2 h) b
  apply le_of_eq
  field_simp

theorem fiber (V : Finset (ι → ℤ)) (M : ℕ) (hL : L.1 ⊆ L.2) (hS : L.2 ⊆ S)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M)
    (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ S, v i = w i)
    (hs : ∀ v ∈ V, ∀ i ∉ S, Allowed b v L (v i))
    {w : ι → ℤ} (hw : w ∈ V) (h0 : ∃ i ∉ S, w i ≠ 0) :
    (#V:ℝ) * (collision (walk w L.2)) ^ #(Sᶜ) ≤ (4/2^b:ℝ) ^ #(Sᶜ) := by
  classical
  let D := (box M).filter (Allowed b w L)
  have hd (v : ι → ℤ) (hv : v ∈ V) (i : ι) (hi : i ∉ S) : v i ∈ D := by
    have hf (T : Finset ι) (ht : T ⊆ S) : walk v T = walk w T :=
      walk_congr fun j hj => he v hv w hw j (ht hj)
    refine mem_filter.mpr ⟨hu _ hv i,?_⟩
    unfold Allowed Fine
    rw [← hf _ hS,← hf _ (hL.trans hS)]
    exact hs v hv i hi
  obtain ⟨i,hi,hwi⟩ := h0
  have hc : 2 ≤ #D := by
    have hz : (0:ℤ) ∈ D := mem_filter.mpr ⟨zero_box _,allowed_zero _ _ _⟩
    by_contra! h
    exact hwi (card_le_one.mp (by omega) _ (hd w hw i hi) _ hz)
  have hv := fiber_size V S D he hd
  calc
    _ ≤ (#D:ℝ)^#(Sᶜ) * collision (walk w L.2)^#(Sᶜ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (pow_nonneg (collision_nonneg _) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (collision_nonneg _))
        (key_size w D hc (fun _ h => (mem_filter.mp h).2)) _

end Bernoulli.Arc
