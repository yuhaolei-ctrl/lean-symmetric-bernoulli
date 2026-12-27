module

public import Bernoulli.CommonChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consequences of a small global score for successive pivot choices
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
variable {H : Family A u K τ} {ht : Table A u K R}
set_option maxHeartbeats 500000

def Quiet (C b : ℝ) (A : Sample (Pos n)) (k : Pos n) :=
  ∑ i, ∑ j, ind (Works C A k i j) ≤ b^2

def QuietAt (C b : ℝ) (A : Sample (Pos n)) (k i : Pos n) :=
  ∑ j, ind (Works C A k i j) ≤ b

theorem quiet_many (hb : 0 < b) (h : score C A < b^3) (S : Finset (Pos n)) :
    Mostly b S (Quiet C b A) := by
  refine Mostly.shrink (S := univ) ?_ (subset_univ S)
  apply mostly_small (a := b^2) (by positivity)
  · exact fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  exact h.le.trans_eq (by ring)

theorem Quiet.many (h : Quiet C b A k) (hb : 0 < b) (S : Finset (Pos n)) :
    Mostly b S (QuietAt C b A k) := by
  refine Mostly.shrink (S := univ) ?_ (subset_univ S)
  apply mostly_small (a := b) hb
  · exact fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  exact le_trans h (by rw [sq])

theorem QuietAt.many (h : QuietAt C b A k i) (S : Finset (Pos n)) :
    Mostly b S (fun j => ¬Works C A k i j) := by
  refine Mostly.shrink (S := univ) ?_ (subset_univ S)
  simpa only [Mostly,not_not] using (show ∑ j, ind (Works C A k i j) ≤ b from h)

theorem Range.budget (hR : Range n K τ) : 0 < τ * sizeR n :=
  mul_pos hR.tp (size_pos n)

theorem Family.room (H : Family A u K τ) : 1000 < (#(pool K u):ℝ) := by
  linarith only [H.dense,H.range.plenty]

end Bernoulli.Pole
