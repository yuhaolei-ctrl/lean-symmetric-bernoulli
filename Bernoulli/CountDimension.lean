module

public import Bernoulli.GridCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound for the initial dimension of a chain of extensions
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Sum

variable {L : Parity.Grid (Unit ⊕ I)}

variable {E : Mat (Unit ⊕ I)} {a x : I → ℤ} {d : ℤ}

omit [Fintype I] [DecidableEq I] in
theorem split_symm (hs : Eᵀ = E) :
    E = augment (unborder E) (fun i => E (inl ()) (inr i)) (E (inl ()) (inl ())) := by
  ext i j
  cases i <;> cases j <;> try rfl
  exact (congrArg (fun M : Mat (Unit ⊕ I) => M (inr _) (inl ())) hs).symm

theorem count_dim {n : ℕ} (A : Mat (Fin n)) (hs : Aᵀ = A) (hm : 0 < m) :
    count A m ≤ (m:ℝ)^(2*n) := by
  induction n generalizing m with
  | zero =>
    simp only [Nat.mul_zero,pow_zero]
    have hi : Subsingleton (Family A m) := by
      refine ⟨fun G H => Subtype.ext ?_⟩
      ext v
      rw [Subsingleton.elim v (0 : Fin 0 → ℤ)]
      exact iff_of_true (G.val.zero_mem) (H.val.zero_mem)
    have h := Fintype.card_le_of_injective (fun _ : Family A m => ()) (fun _ _ _ => hi.elim _ _)
    simp only [Fintype.card_unit] at h
    unfold count
    exact_mod_cast h
  | succ n ih =>
    let e := firstEquiv n
    have he := submatrix_symm hs e
    rw [count_relabel A e,split_symm he]
    conv_rhs => rw [← Fintype.card_fin n]
    exact grow_count (fun k hk => by
      rw [Fintype.card_fin]
      exact ih _ (submatrix_symm he inr) hk) _ _ hm

theorem count_bound (hs : Aᵀ = A) (hm : 0 < m) :
    count A m ≤ (m:ℝ)^(2*Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  rw [count_relabel A e]
  exact count_dim _ (submatrix_symm hs e) hm

end Bernoulli.Frame
