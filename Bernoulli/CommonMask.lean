module

public import Bernoulli.MaskBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One small mask simultaneously separates every nonzero tone
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open Spectrum

def Stable (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l u : ℕ)
    (J : Finset (Fin n)) : Prop :=
  ∀ p ∈ tones l, p ≠ 0 → ∃ S ⊆ J, Apart v U l p S ∧ (n:ℝ) ≤ (#S:ℝ)*u^3

theorem common_mask (w : Scale n l u) {A : Sample (Fin n)} (hA : ¬BitSingular A)
    (hv : v ∈ Profile.nullGroup q A) (hl : height n l u ≤ log (addOrderOf v))
    (h : Cover u v U) (hu : Separated U) :
    ∃ J, 10^10 * (#J:ℝ) ≤ n ∧ Stable v U l u J := by
  let bad := fun p (m : Fin n → Fin thinning) => p ≠ 0 ∧
    ¬∃ S ⊆ chosen m, Apart v U l p S ∧ (n:ℝ) ≤ (#S:ℝ)*u^3
  have hb : prob (fun m => ∃ p ∈ tones l, bad p m) ≤ 1/4 := by
    refine le_trans (prob_union_le (tones l) bad _ ?_) w.mask_budget
    intro p hp
    by_cases hp' : p = 0
    · refine le_trans (prob_mono (Q := fun _ => False) (fun m h => h.1 hp')) ?_
      simpa [prob_eq_mean,mean_const] using (exp_pos (-(n:ℝ)/(10^13*u^2))).le
    obtain ⟨S,hs,he⟩ := long_apart w hA hv hl h hu (mem_tones.mp hp) hp'
    refine le_trans (prob_mono ?_) (mask_loss w S he)
    intro m hm
    exact lt_of_not_ge (fun ht => hm.2 ⟨S ∩ chosen m,inter_subset_right,
      apart_sub hs inter_subset_left,ht⟩)
  by_contra hh
  have hc := (prob_or_le _ _).trans (add_le_add w.small_mask hb)
  have ht : prob (fun _ : Fin n → Fin thinning => True) ≤ 1/4+1/4 := by
    refine le_trans (prob_mono ?_) hc
    intro m _
    by_cases hm : (n:ℝ) < 10^10*(#(chosen m):ℝ)
    · exact Or.inl hm
    right
    by_contra h'
    refine hh ⟨chosen m,le_of_not_gt hm,?_⟩
    intro p hp hp'
    exact Classical.byContradiction fun h0 => h' ⟨p,hp,hp',h0⟩
  rw [prob_true] at ht
  norm_num at ht

end Bernoulli.Cube
