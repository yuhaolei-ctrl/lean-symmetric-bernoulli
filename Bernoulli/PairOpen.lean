module

public import Bernoulli.JointPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A necessary pair of short binary extensions of a common minor
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

open Matrix Sum

variable {D : Sample (Fin (m+2))}

def TwoBranches (R : Sample (Two m)) :=
  Branch (core (core R)) (cross (cross (headRow R))) ∧
    Branch (core (core R)) (cross (headRow (core R)))

def flip : Two m ≃ Two m := Equiv.swap (inl ()) (inr (inl ()))

@[simp] theorem flip_one : (flip (m := m)) (inl ()) = inr (inl ()) := Equiv.swap_apply_left _ _
@[simp] theorem flip_two : (flip (m := m)) (inr (inl ())) = inl () := Equiv.swap_apply_right _ _

@[simp] theorem flip_rest (i : Fin m) : flip (inr (inr i)) = inr (inr i) :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

theorem single_branch (hd : ¬BitSingular D) (h : ¬HasMinor D)
    (e : Two m ≃ Fin (m+2)) (hp : Dominates D (e (inl ())) (e (inr (inl ())))) :
    Branch (core (core (relabel e D))) (cross (headRow (core (relabel e D)))) :=
  bounded_branch (witness_one hd h e hp) (witness_kernel h e) hp.1
    (fun i => hp.2 (e (inr (inr i))))

theorem both_branches (hd : ¬BitSingular D) (h : ¬HasMinor D)
    (e : Two m ≃ Fin (m+2)) (hp : Dominates D (e (inl ())) (e (inr (inl ()))))
    (hr : Dominates D (e (inr (inl ()))) (e (inl ()))) : TwoBranches (relabel e D) := by
  have hb := single_branch hd h (flip.trans e) (by simpa using hr)
  have he : core (core (relabel (flip.trans e) D)) = core (core (relabel e D)) := by
    apply sample_ext
    intro i j
    simp only [core_apply,relabel_apply,Equiv.trans_apply,flip_rest]
  have hc : cross (headRow (core (relabel (flip.trans e) D))) =
      cross (cross (headRow (relabel e D))) := by
    funext i
    simp only [cross,headRow,row,core_apply,relabel_apply,Equiv.trans_apply,flip_rest,flip_two]
  rw [he,hc] at hb
  exact ⟨hb,single_branch hd h e hp⟩

abbrev Positions (m : ℕ) := Fin (m+2) × Fin (m+1)

def movePair (p : Positions m) : Two m ≃ Fin (m+2) :=
  (Equiv.sumCongr (Equiv.refl _) (moveFirst p.2)).trans (moveFirst p.1)

theorem pair_open (hd : ¬BitSingular D) (h : ¬HasMinor D) :
    ∃ p ∈ (univ : Finset (Positions m)), TwoBranches (relabel (movePair p) D) := by
  obtain ⟨i,j,he,hi,hj⟩ := peak_pair hd h
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he.symm
  refine ⟨(i,k),mem_univ _,both_branches hd h _ ?_ ?_⟩ <;>
    simp [movePair,hk,hi,hj]

end Edge

end Bernoulli.Profile
