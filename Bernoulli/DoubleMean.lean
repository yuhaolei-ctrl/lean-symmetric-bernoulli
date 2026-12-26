module

public import Bernoulli.PairOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the zero diagonal case is a second moment on a smaller matrix
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

open Matrix Sum

variable {D : Sample (Fin (m+2))}

noncomputable def share (B : Sample (Fin m)) := (branchCount B:ℝ) / 2^m

theorem share_prob (B : Sample (Fin m)) : share B = prob (Branch B) := by
  simp [share,prob,branchCount,Nat.card_eq_fintype_card]

theorem cross_prob {I : Type} [Fintype I] (P : (I → Bool) → Prop) :
    prob (fun u => P (cross u)) = prob P := by
  let e : (Unit ⊕ I → Bool) ≃ Bool × (I → Bool) :=
    ⟨fun u => (u (inl ()),cross u),fun p => pack p.1 p.2,pack_cross,fun _ => rfl⟩
  rw [← prob_snd (X := Bool) P]
  exact prob_equiv e (fun _ => Iff.rfl)

theorem pair_mean (m : ℕ) :
    prob (TwoBranches (m := m)) = mean (fun B : Sample (Fin m) => share B ^ 2) := by
  let P := fun (C : Sample (Unit ⊕ Fin m)) (u : Two m → Bool) =>
    Branch (core C) (cross (cross u)) ∧ Branch (core C) (cross (headRow C))
  have he : prob (TwoBranches (m := m)) = prob (fun p : Sample (Unit ⊕ Fin m) × (Two m → Bool) => P p.1 p.2) :=
    prob_equiv (borderEquiv _) (fun _ => Iff.rfl)
  have hp (C) : prob (P C) = share (core C) * ind (Branch (core C) (cross (headRow C))) := by
    unfold P
    rw [prob_eq_mean]
    simp_rw [ind_and]
    rw [mean_mul_const,← prob_eq_mean,cross_prob (fun x => Branch (core C) (cross x)),
      cross_prob,share_prob]
  rw [he,prob_prod P]
  simp_rw [hp]
  let g := fun (B : Sample (Fin m)) (u : Unit ⊕ Fin m → Bool) =>
    share B * ind (Branch B (cross u))
  refine (mean_equiv (borderEquiv _) (g := fun p => g p.1 p.2) (fun _ => rfl)).trans ?_
  rw [mean_prod g]
  apply congrArg mean
  funext B
  unfold g
  rw [mean_const_mul,← prob_eq_mean,cross_prob,← share_prob,sq]

def Closed (D : Sample (Fin (m+2))) := ¬ BitSingular D ∧ ¬ HasMinor D

theorem closed_bound (m : ℕ) :
    prob (Closed (m := m)) ≤ ((m:ℝ)+2)^2 * mean (fun B : Sample (Fin m) => share B ^ 2) := by
  have ht := prob_union_le univ
    (fun p D => TwoBranches (relabel (movePair (m := m) p) D))
    (prob (TwoBranches (m := m)))
    (fun p _ => (prob_equiv (relabel (movePair p)) (Q := TwoBranches) fun _ => Iff.rfl).le)
  refine (prob_mono (fun _ h => pair_open h.1 h.2)).trans (ht.trans ?_)
  rw [card_univ,pair_mean]
  apply mul_le_mul_of_nonneg_right _ (mean_nonneg fun _ => sq_nonneg _)
  simp only [Positions,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [Nat.cast_nonneg (α := ℝ) m]

end Edge

end Bernoulli.Profile
