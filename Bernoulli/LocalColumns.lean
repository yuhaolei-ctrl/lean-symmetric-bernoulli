module

public import Bernoulli.PivotRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring the no-gaps bound to normalized inverse column combinations
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}

theorem Data.image_off (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0)
    (h₁ : r ≠ k) (h₂ : r ≠ i) : (bits A *ᵥ col A u k i) r = 0 := by
  rw [H.image hk hi,Pi.sub_apply,spike,spike,Pi.single_eq_of_ne h₁,Pi.single_eq_of_ne h₂,sub_zero]

theorem Data.image_at (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0)
    (h : i ≠ k) : (bits A *ᵥ col A u k i) i = (u i)⁻¹ := by
  rw [H.image hk hi,Pi.sub_apply,spike,spike,Pi.single_eq_same,Pi.single_eq_of_ne h,sub_zero]

theorem Data.col_ne (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (h : i ≠ k) :
    col A u k i ≠ 0 := by
  intro he
  have hx := H.image_at hk hi h
  rw [he,mulVec_zero,Pi.zero_apply] at hx
  exact (inv_ne_zero hi) hx.symm

theorem Data.col_local (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) :
    Local A k (col A u k i) :=
  local_of (i := i) (j := i) (col_zero _ _ _ _) fun _ hr he _ => H.image_off hk hi hr he

theorem Data.combo_local (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (hj : u j ≠ 0)
    (a b : ℝ) : Local A k (a • col A u k i - b • col A u k j) := by
  refine local_of (i := i) (j := j) ?_ ?_
  · rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,col_zero,col_zero,smul_zero,smul_zero,sub_zero]
  intro r hr hi' hj'
  rw [mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    H.image_off hk hi hr hi',H.image_off hk hj hr hj',smul_zero,smul_zero,sub_zero]

theorem Family.mass_bound (H : Family A u K τ) (hk : Regular K u k)
    (hv : Local A k v) (hs : τ * sizeR n ≤ (#S:ℝ)) :
    (1/K)^2 * energy v ≤ mass S v := by
  have hr : (#S:ℝ) ≤ #(restrictSet k S) + (1:ℝ) := by exact_mod_cast (restrict_size k S).2
  have ht : τ/4*(Fintype.card (Fin (n+2)):ℝ) ≤ #(restrictSet k S) := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
    have hp := H.range.plenty
    rw [sizeR] at hs hp
    linarith only [hs,hp,hr,H.range.tp]
  rw [← omit_energy hv.1]
  exact (H.gaps k hk _ hv.2 _ ht).trans (restrict_mass _ _ _)

end Bernoulli.Pole
