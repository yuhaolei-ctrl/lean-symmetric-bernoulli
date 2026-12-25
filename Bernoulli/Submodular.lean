module

public import Bernoulli.GramStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodularity of the logarithmic lattice height

For a saturated first argument, cut the second lattice by a hyperplane
containing the first. Adjoining one generator to both smaller lattices
reduces the comparison to monotonicity of least squared distance.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I : Type} [Fintype I] {U V : Grid I}

theorem grow_rank {v : I → ℤ} (f : (I → ℤ) →ₗ[ℤ] ℤ) (h : U ≤ LinearMap.ker f)
    (hv : f v ≠ 0) : finrank ℤ (grow U v) = finrank ℤ U + 1 :=
  (grow_formula (finBasis ℤ U) f h hv).1

theorem volume_submod (hs : Separated U) (V : Grid I) :
    finrank ℤ (U ⊔ V : Grid I) + finrank ℤ (U ⊓ V : Grid I) =
      finrank ℤ U + finrank ℤ V ∧
    sqvol (U ⊔ V) * sqvol (U ⊓ V) ≤ sqvol U * sqvol V := by
  classical
  induction d : finrank ℤ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases he : V ≤ U
    · rw [sup_eq_left.mpr he,inf_eq_right.mpr he,d]
      exact ⟨rfl,le_rfl⟩
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬(V : Set (I → ℤ)) ⊆ U from he)
    obtain ⟨f,hf,hn⟩ := hs x hx'
    have hn' : ¬ V ≤ LinearMap.ker f := fun h => hn (h hx)
    obtain ⟨v,hv,hV⟩ := split_off f hn'
    let W := V ⊓ LinearMap.ker f
    have hw : W ≤ LinearMap.ker f := inf_le_right
    have hr : finrank ℤ V = finrank ℤ W + 1 :=
      (congrArg (fun L : Grid I => finrank ℤ L) hV).trans (grow_rank f hw hv)
    obtain ⟨hr',hl⟩ := ih (finrank ℤ W) (by omega) W rfl
    have h1 : U ⊓ V = U ⊓ W := by
      exact le_antisymm (le_inf inf_le_left
        (le_inf inf_le_right (inf_le_left.trans hf))) (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    have h2 : U ⊔ V = grow (U ⊔ W) v := by
      calc
        _ = U ⊔ grow W v := congrArg (fun L : Grid I => U ⊔ L) hV
        _ = _ := (sup_assoc _ _ _).symm
    rw [h1,h2,grow_rank f (sup_le hf hw) hv]
    constructor
    · omega
    have hm := extension_le (show W ≤ U ⊔ W from le_sup_right) f (sup_le hf hw) hv
    rw [← show V = grow W v from hV] at hm
    apply le_of_mul_le_mul_right _ (sqvol_pos W)
    calc
      _ = sqvol (grow (U ⊔ W) v) * sqvol W * sqvol (U ⊓ W) := by ring
      _ ≤ sqvol V * sqvol (U ⊔ W) * sqvol (U ⊓ W) :=
        mul_le_mul_of_nonneg_right hm (sqvol_pos _).le
      _ = sqvol V * (sqvol (U ⊔ W) * sqvol (U ⊓ W)) := mul_assoc _ _ _
      _ ≤ sqvol V * (sqvol U * sqvol W) :=
        mul_le_mul_of_nonneg_left hl (sqvol_pos _).le
      _ = _ := by ring

theorem log_submod (hs : Separated U) (V : Grid I) :
    logSq (U ⊔ V) + logSq (U ⊓ V) ≤ logSq U + logSq V := by
  have hh := (volume_submod hs V).2
  have hp (L : Grid I) : (0:ℝ) < sqvol L := Int.cast_pos.mpr (sqvol_pos _)
  have ht := Real.log_le_log (Int.cast_pos.mpr (mul_pos (sqvol_pos _) (sqvol_pos _)) :
    (0:ℝ) < ((sqvol (U ⊔ V) * sqvol (U ⊓ V):ℤ):ℝ)) (Int.cast_le.mpr hh)
  rw [Int.cast_mul,Int.cast_mul,Real.log_mul (hp _).ne' (hp _).ne',Real.log_mul (hp _).ne' (hp _).ne'] at ht
  exact ht

end Bernoulli.Parity
