module

public import Bernoulli.CyclicCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The new coordinate generates the quotient up to the old column index
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

variable {g : ℕ} {v : I → ℤ} {B : Sample I}

open Sum

omit [DecidableEq I] in
theorem aug_tail {R : Type} [CommRing R] (A : Matrix I I R) (v : I → R) (d : R)
    (a : Unit ⊕ I → R) :
    (augment A v d *ᵥ a) ∘ inr = a (inl ()) • v + A *ᵥ (a ∘ inr) := by
  funext i
  change (augment A v d *ᵥ a) (inr i) = _
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm (a (inl ()))]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem aug_symm {R : Type} {A : Matrix I I R} (ha : Aᵀ = A) (v : I → R) (d : R) :
    (augment A v d)ᵀ = augment A v d := by
  ext (i|i) (j|j)
  · rfl
  · rfl
  · rfl
  exact congrFun (congrFun ha i) j

omit [DecidableEq I] in
theorem CyclicCover.border (h : CyclicCover A g v) (d : ℤ) :
    CyclicCover (augment A v d) g (Sum.elim (fun _ => 1) (fun _ => 0)) := by
  intro w
  obtain ⟨a,b,hb⟩ := h (w ∘ inr)
  let z := Sum.elim (fun _ : Unit => b) a
  let C := augment A v d
  refine ⟨z,(g:ℤ)*w (inl ()) - (C *ᵥ z) (inl ()),?_⟩
  funext i
  cases i with
  | inl i =>
    change (C *ᵥ z) (inl ()) + ((g:ℤ)*w (inl ()) - (C *ᵥ z) (inl ()))*1 = (g:ℤ)*w (inl ())
    ring
  | inr i =>
    rw [Pi.add_apply,Pi.smul_apply,Sum.elim_inr,smul_eq_mul,mul_zero,add_zero]
    change ((augment A v d *ᵥ z) ∘ inr) i = _
    rw [aug_tail,add_comm]
    exact congrFun hb i

theorem border_control (hb : ¬BitSingular B) (hv : cyclicIndex B v ≤ P)
    {d : ℤ} (ha : (augment (intBits B) v d).det ≠ 0) :
    Controlled P (augment (intBits B) v d) :=
  ((basic_cover B v).border d).control ha (cyclic_pos hb v) hv

end Bernoulli.Frame
