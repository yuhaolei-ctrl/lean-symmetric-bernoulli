module

public import Bernoulli.PlaneAxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equality is visible on the ordinary rows
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}

def Light (A : Sample (Idx n)) (z : Vec n) :=
  ∀ i : Idx n, |(over (intBits A) *ᵥ z) i| ≤ (Reverse.radius n:ℝ)

theorem light_zero (A : Sample (Idx n)) : Light A 0 := by
  intro i
  rw [mulVec_zero,Pi.zero_apply,abs_zero]
  positivity

theorem bit_limit (b : Bool) (n : ℕ) : |bit b| ≤ (Reverse.radius n:ℝ) := by
  have ht : (1:ℝ) ≤ Reverse.radius n := by
    exact_mod_cast (by unfold Reverse.radius; positivity : 0 < Reverse.radius n)
  cases b <;> simp only [bit_true,bit_false,abs_one,abs_zero] <;> linarith

theorem light_axis (A : Sample (Idx n)) (i : Idx n) : Light A (axis i) := by
  intro j
  rw [over_bits,axis,mulVec_single_one]
  exact bit_limit _ _

theorem carried (ha : Pass H l u v A) (hl : Complete (intBits A) L)
    (hm : Z ∈ L) (h0 : ∀ i : Fin n, (over (intBits A) *ᵥ Z) (ordinary i) = 0)
    (h1 : ∀ i, |(over (intBits A) *ᵥ Z) i| ≤ 2*(Reverse.radius n:ℝ))
    (h2 : |form (intBits A) Z Z| ≤ 4*(Reverse.radius n:ℝ)) : Z = 0 := by
  obtain ⟨w,hw⟩ := hl.integral_image hm
  have he : w = shock (w right,w left) := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    have hi := h0 i
    rw [hw] at hi
    exact Int.cast_eq_zero.mp (show (w (ordinary i):ℝ) = 0 from hi)
  have hb (i) : |w i| ≤ 4*(Reverse.radius n:ℤ)+1 := by
    have hi := h1 i
    rw [hw] at hi
    change |(w i:ℝ)| ≤ _ at hi
    rw [← Int.cast_le (R := ℝ),Int.cast_abs]
    push_cast
    linarith only [hi,Nat.cast_nonneg (α := ℝ) (Reverse.radius n)]
  exact shock_zero ha.clean ha.inv (hw.trans (congrArg realVec he)) (hb _) (hb _)
    (hl.integral _ hm _ hm) (by linarith only [h2])

theorem faithful (ha : Pass H l u v A) (hl : Complete (intBits A) L)
    (hz : Z ∈ L) (hw : W' ∈ L) (lz : Light A Z) (lw : Light A W')
    (hz' : |form (intBits A) Z Z| ≤ (Reverse.radius n:ℝ))
    (hw' : |form (intBits A) W' W'| ≤ (Reverse.radius n:ℝ))
    (hp : |form (intBits A) Z W'| ≤ (Reverse.radius n:ℝ))
    (he : ∀ i : Fin n, (over (intBits A) *ᵥ Z) (ordinary i) =
        (over (intBits A) *ᵥ W') (ordinary i)) : Z = W' := by
  apply sub_eq_zero.mp
  refine carried ha hl (hl.sub hz hw) ?_ ?_ ?_
  · intro i
    rw [mulVec_sub,Pi.sub_apply,he,sub_self]
  · intro i
    rw [mulVec_sub,Pi.sub_apply,two_mul]
    exact (abs_sub _ _).trans (add_le_add (lz i) (lw i))
  have hh : form (intBits A) (Z-W') (Z-W') =
      form (intBits A) Z Z - form (intBits A) Z W' -
      (form (intBits A) Z W' - form (intBits A) W' W') := by
    conv_rhs => rhs; lhs; rw [form_symm (intBits_symmetric A)]
    simp only [form,mulVec_sub,sub_dotProduct,dotProduct_sub]
    ring
  rw [hh,show 4*(Reverse.radius n:ℝ) = ((Reverse.radius n:ℝ)+Reverse.radius n) +
    ((Reverse.radius n:ℝ)+Reverse.radius n) by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hz' hp))
    ((abs_sub _ _).trans (add_le_add hp hw')))

end Bernoulli.Plane
