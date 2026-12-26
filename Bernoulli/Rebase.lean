module

public import Bernoulli.MoveFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transported maximal extension contains the new integer lattice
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
variable {U V' : MapR n}

noncomputable def rebase (X : Scene n) (P Q : Point n) : Scene n :=
  ⟨X.D,table X P Q,(switchMat P Q).mulVec ⁻¹' X.L⟩

theorem move_new (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hi : (table X P Q).det ≠ 0) : Motion (switchMat P Q) (rebase X P Q) X :=
  ⟨isUnit_iff_ne_zero.mpr ((table_det h hp hq).mp hi),rfl,fun i => change_axis _ _ (ordinary i),
    h.table_eq hp hq,fun _ => Iff.rfl⟩

theorem members_sum (h : Sound X) {f : Idx n → Vec n} {s : Finset (Idx n)}
    (hf : ∀ i, f i ∈ X.L) : ∑ i ∈ s, f i ∈ X.L := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using h.complete.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact h.complete.add (hf i) ih

theorem new_std (h : Sound X) (hp : Valid X P) (hq : Valid X Q) (w : Idx n → ℤ) :
    switchMat P Q *ᵥ realVec w ∈ X.L := by
  have he : switchMat P Q *ᵥ realVec w = ∑ i, (w i:ℝ) • placed P Q i := by
    funext j
    rw [Finset.sum_apply]
    unfold mulVec dotProduct
    apply sum_congr rfl
    intro i _
    exact mul_comm (placed P Q i j) (w i:ℝ)
  rw [he]
  apply members_sum h
  intro i
  apply h.complete.scale
  rcases i with _|(_|i)
  · exact hq.mem
  · exact hp.mem
  exact h.axis_mem _

theorem new_complete (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hi : (table X P Q).det ≠ 0) : Complete (table X P Q) (rebase X P Q).L := by
  have m := move_new h hp hq hi
  let U := switchMat P Q
  refine ⟨new_std h hp hq,fun x hx y hy => ?_,?_⟩
  · rw [← show form X.C (U *ᵥ x) (U *ᵥ y) = form (table X P Q) x y from m.pairing x y]
    exact h.complete.integral _ hx _ hy
  intro x hx hx'
  apply h.complete.maximal
  · rw [m.pairing]; exact hx
  intro y hy
  have hh : U⁻¹ *ᵥ y ∈ (rebase X P Q).L := (m.symm.mem _).mpr hy
  have he := m.pairing x (U⁻¹ *ᵥ y)
  rw [show switchMat P Q *ᵥ U⁻¹ *ᵥ y = y from m.onto y] at he
  rw [he]
  exact hx' _ hh

theorem new_sound (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hi : (table X P Q).det ≠ 0) : Sound (rebase X P Q) :=
  ⟨h.core,aug_symm (aug_symm (intBits_symmetric X.D) _ _) _ _,hi,fun _ _ => rfl,
    new_complete h hp hq hi⟩

end Bernoulli.Plane
