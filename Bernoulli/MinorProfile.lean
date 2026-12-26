module

public import Bernoulli.PadCoordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interlacing through a principal deletion with the first entry constrained to zero
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}

open Matrix Sum

variable {C : Sample (Fin (m+1))}

def join (q : ℕ) (i : Fin (m+1)) (C : Sample (Fin (m+1))) :=
  query (wordVec (ZMod q) (cross (row (inl ()) (relabel (moveFirst i) C))))

def inside (q : ℕ) (i : Fin (m+1)) (C : Sample (Fin (m+1))) :=
  nullGroup q (minorAt i C) ⊓ (join q i C).ker

theorem minor_step (q : ℕ) (i : Fin (m+1)) (C : Sample (Fin (m+1))) :
    CyclicStep (nullGroup q (minorAt i C)) (nullGroup q (relabel (moveFirst i) C))
      (inside q i C) first := by
  let R := relabel (moveFirst i) C
  let z := row (inl ()) R
  have he : binary (ZMod q) R = augment (binary (ZMod q) (minorAt i C))
      (wordVec (ZMod q) (cross z)) (pick 1 (z (inl ()))) := by
    conv_lhs => rw [← border_core R]
    ext i j
    rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> rfl
  change CyclicStep _ (solutions (binary (ZMod q) R)) _ _
  rw [he]
  exact modular_step _ _ _

omit [NeZero q] in
theorem pad_mem {i : Fin (m+1)} (hv : v ∈ inside q i C) :
    pad (moveFirst i) v ∈ nullGroup q C := by
  let R := relabel (moveFirst i) C
  let z := row (inl ()) R
  let d := addOrderOf v
  have hu : v ∈ cut (inside q i C) d := ⟨hv,addOrderOf_nsmul_eq_zero _⟩
  have he : binary (ZMod q) R = augment (binary (ZMod q) (minorAt i C))
      (wordVec (ZMod q) (cross z)) (pick 1 (z (inl ()))) := by
    conv_lhs => rw [← border_core R]
    ext i j
    rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> rfl
  refine (cut_le _ d) ((cut_relabel (moveFirst i) C d _).mp ?_)
  rw [pad_in]
  change Sum.elim _ v ∈ cut (solutions (binary (ZMod q) R)) d
  rw [he,zero_first _ rfl]
  exact hu

theorem inter_minor (q : ℕ) [NeZero q] (i : Fin (m+1)) (C : Sample (Fin (m+1))) :
    Interlaces (inside q i C) (nullGroup q C) := by
  have h := minor_step q i C
  have he : CyclicStep (inside q i C) (nullGroup q (relabel (moveFirst i) C))
      (inside q i C) first := ⟨le_rfl,h.2⟩
  intro d e hd h0
  rw [← num_relabel (moveFirst i) C d,← num_relabel (moveFirst i) C e]
  exact he.interlaces d e hd h0

theorem score_unit {G : Type} [AddCommGroup G] (K : AddSubgroup G) (j : ℕ) :
    score K j 1 = 0 := by
  have : Subsingleton (cut K 1) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx := x.property.2
    have hy := y.property.2
    rw [one_smul] at hx hy
    exact hx.trans hy.symm
  let : Unique (cut K 1) := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  rw [score,num,Nat.card_unique]
  simp

theorem minor_W (q : ℕ) [NeZero q] (i : Fin (m+1)) (C : Sample (Fin (m+1))) (j : ℕ) :
    W (nullGroup q C) (j+1) ≤ W (nullGroup q (minorAt i C)) j := by
  rw [← profile_relabel (moveFirst i) C]
  have he := (minor_step q i C).interlaces
  have hd := (pivot_best (nullGroup q (relabel (moveFirst i) C)) (j+1)).pos
  have ht := he.delta j hd (one_dvd _)
  rw [score_unit,score_unit,sub_zero,sub_zero] at ht
  exact ht.trans (lower _ _ hd)

end Edge

end Bernoulli.Profile
