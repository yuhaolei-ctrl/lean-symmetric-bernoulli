module

public import Bernoulli.BallFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for separated attainable right hand sides
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

omit [DecidableEq I] in
theorem equations_iff {v z : I → ℤ} {B : Sample I} :
    Equations v z B ↔ intBits B *ᵥ v = z := by
  rw [funext_iff]
  exact forall_congr' fun i => by rw [← word_dot]; rfl

theorem many_targets (hq : 0 < q) (hs : 0 < s) (v : I → ℤ) (P : Sample I → Prop)
    (hd : ∀ A B, P A → P B → ∀ i, (q:ℤ) ∣ (intBits A *ᵥ v) i - (intBits B *ᵥ v) i)
    (hc : ∀ A B, P A → P B → energy (realVec (intBits A *ᵥ v) - realVec (intBits B *ᵥ v)) ≤
      ((q*s:ℕ):ℝ)^2 * (10 * Fintype.card I)) :
    ∃ z, prob P ≤ (s*4096:ℝ)^Fintype.card I * prob (Equations v z) := by
  classical
  let Y := (univ.filter P).image (fun A => intBits A *ᵥ v)
  have he (x : Y) : ∃ B, P B ∧ intBits B *ᵥ v = x.val := by
    obtain ⟨B,hB,hx⟩ := mem_image.mp x.property
    exact ⟨B,(mem_filter.mp hB).2,hx⟩
  choose g hg hg' using he
  have hn : #Y ≤ (s*4096)^Fintype.card I := by
    have ht := ball_count (T := ↥Y) (v := Subtype.val) hq hs Subtype.val_injective
      (by
        intro x y i
        rw [← hg' x,← hg' y]
        exact hd _ _ (hg x) (hg y) i)
      (by
        intro x y
        rw [← hg' x,← hg' y]
        exact hc _ _ (hg x) (hg y))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using ht
  have hP : prob P ≤ ∑ z ∈ Y, prob (Equations v z) := by
    refine (prob_mono ?_).trans (prob_union_le_sum Y (Equations v))
    exact fun A ha => ⟨_,mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩,equations_iff.mpr rfl⟩
  rcases Y.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty] at hP
    exact ⟨0,hP.trans (mul_nonneg (by positivity) (prob_nonneg _))⟩
  obtain ⟨z,_,hz⟩ := exists_max_image Y (fun y => prob (Equations v y)) h
  refine ⟨z,hP.trans ((sum_le_sum hz).trans ?_)⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (prob_nonneg _)

theorem real_app (B : Sample I) (v : I → ℤ) :
    realVec (intBits B *ᵥ v) = bits B *ᵥ realVec v := by
  rw [← cast_bits]
  exact funext <| RingHom.map_mulVec (Int.castRingHom ℝ) (intBits B) v

end Bernoulli.Arc
