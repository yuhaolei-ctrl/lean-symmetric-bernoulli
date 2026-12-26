module

public import Bernoulli.IntrinsicCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering integral mixed differences from planar residue labels
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

open Module Submodule
variable {X : J → Bool → ℤ} {M : ℕ} {H : Matrix J J ℝ}

theorem plane_clear (hm : 0 < M) (hc : ∀ i j, Whole ((M:ℝ)*binaryForm a b (X i) (X j))) :
    ∃ e : J → Fin (M^2), ∀ i k, e i = e k → ∀ j,
      Whole (binaryForm a b (X i) (X j) - binaryForm a b (X k) (X j)) := by
  let L : Parity.Grid Bool := span ℤ (Set.range X)
  obtain ⟨e,he⟩ := grid_code L hm
  let F (i) : L := ⟨X i,subset_span (Set.mem_range_self i)⟩
  refine ⟨fun i => e (F i),fun i k h j => ?_⟩
  obtain ⟨z,hz,ht⟩ := he (F i) (F k) h
  change X i - X k = (M:ℤ) • z at ht
  rw [← binary_sub,ht,binary_smul,Int.cast_natCast]
  exact binary_span hz _ fun i => hc i j

theorem whole_mixed (hc : ∀ i j, Whole ((M:ℝ)*H i j)) (i j k l) :
    Whole ((M:ℝ)*mixed H i j k l) := by
  rw [mixed,mul_sub,mul_sub,mul_sub]
  exact ((hc i j).sub (hc i l)).sub ((hc k j).sub (hc k l))

theorem rectangle_code (o : J) (hm : 0 < M)
    (hs : ∀ i j, Whole (mixed H i j o o - binaryForm a b (X i) (X j)))
    (hc : ∀ i j, Whole ((M:ℝ)*H i j)) :
    ∃ e : J → Fin (M^2), ∀ i k, e i = e k → ∀ j l, Whole (mixed H i j k l) := by
  have hh (i j) : Whole ((M:ℝ)*binaryForm a b (X i) (X j)) := by
    have ht := (hs i j).scale M
    rw [Int.cast_natCast,mul_sub] at ht
    exact ht.shift.mp (whole_mixed hc i j o o)
  obtain ⟨e,he⟩ := plane_clear hm hh
  refine ⟨e,fun i k h j l => ?_⟩
  have hu (t : J) : Whole (mixed H i t o o - mixed H k t o o) := by
    convert ((hs i t).sub (hs k t)).add (he i k h t) using 1
    ring
  convert (hu j).sub (hu l) using 1
  unfold mixed
  ring

end Bernoulli.Reverse
