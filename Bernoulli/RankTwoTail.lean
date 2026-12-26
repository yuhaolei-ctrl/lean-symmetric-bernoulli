module

public import Bernoulli.SchurPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single exceptional set for all rational corrections of rank at most two
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

open Module Submodule
variable {P Q : Matrix I I ℝ} {L : Parity.Grid I} {B : Sample (Fin n)}

def Correction (Q P : Matrix I I ℝ) :=
  ∃ f : (I → ℤ) →ₗ[ℤ] (Bool → ℤ), ∀ y, f y = 0 → Q *ᵥ realVec y = P *ᵥ realVec y

omit [DecidableEq I] in
theorem correction_rank (L : Parity.Grid I) (f : (I → ℤ) →ₗ[ℤ] (Bool → ℤ)) :
    finrank ℤ L ≤ finrank ℤ (L ⊓ LinearMap.ker f : Parity.Grid I) + 2 := by
  let h := f.comp L.subtype
  have h3 := h.finrank_range_add_finrank_ker
  have h4 := grid_le (LinearMap.range h)
  rw [Fintype.card_bool] at h4
  let g : LinearMap.ker h →ₗ[ℤ] (L ⊓ LinearMap.ker f : Parity.Grid I) :=
    { toFun := fun v => ⟨v.val.val,v.val.property,v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective g :=
    by
      intro a b e
      have he := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext he)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  omega

omit [DecidableEq I] in
theorem transfer (h : Correction Q P) (hi : Isotropic Q L) (hm : 16 ≤ m) :
    Nearly P L m := by
  obtain ⟨f,hf⟩ := h
  refine ⟨L ⊓ LinearMap.ker f,inf_le_left,?_,by have := correction_rank L f; omega⟩
  intro v hv w hw
  rw [← hf w hw.2]
  exact hi _ hv.1 _ hw.1

def ModifiedFailure (u : ℕ) (A : Sample (Fin n)) : Prop :=
  ¬BitSingular A ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (x : J → Fin n → ℤ) (M : Matrix J J ℤ) (H : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ),
    Correction Q (bits A)⁻¹ ∧ Pairs x Q M ∧ Function.Injective x ∧
    (∀ j i, |x j i| ≤ ((1:ℕ):ℤ)) ∧ (∀ i j, |M i j| ≤ (H:ℤ)) ∧
    (H:ℝ) * ((2:ℝ)^u)^110 ≤ n ∧ (n:ℝ) ≤ totalLog J * 2^u

theorem modified_tail (w : Window n l u) :
    prob (ModifiedFailure (n := n) u) ≤ ((n:ℝ)+1)^2 * (1/2:ℝ)^(n*u) := by
  refine le_trans (prob_mono ?_) (isotropic_tail (Nat.two_pow_pos _)
    w.first_pos w.parameters w.digits_cost u)
  rintro A ⟨ha,J,hJ,hj,x,M,H,Q,hq,h,hi,hx,hp,hH,hj'⟩
  have hn : Fintype.card (Fin n) ≤ 2^l := (Fintype.card_fin _).le.trans w.hi.le
  have hs : selectionLoss (Fintype.card (Fin n)) 1 H (5*u) (5*u) < totalLog J := by
    rw [Fintype.card_fin]
    exact w.loss_lt hH hj'
  obtain ⟨L,hl,hg,_,hr,hh⟩ := many_pairings (5*u) (5*u) h hi hx hp hn hs
  rw [Fintype.card_fin] at hr hh
  obtain ⟨t,_,he,ho,ht⟩ := w.record hg (w.retained hH hj' hr) hh
  exact ⟨ha,L,t,transfer hq hl (by have := he.2.2.1; omega),he,ho,ht⟩

end Bernoulli.Reverse
