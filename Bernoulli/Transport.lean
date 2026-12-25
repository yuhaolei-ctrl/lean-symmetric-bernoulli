module

public import Bernoulli.Match
public import Bernoulli.Probability
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Relabelling and uniform probabilities

We shall isolate one index using the type `Unit ⊕ ι`. All probabilities are
unchanged under simultaneous relabelling of rows and columns.
-/

@[expose] public section

namespace Bernoulli

open Sum

variable {Ω Ω' ι κ : Type}

theorem prob_equiv [Finite Ω] [Finite Ω'] (e : Ω ≃ Ω') {P : Ω → Prop} {Q : Ω' → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : prob P = prob Q := by
  rw [prob, prob, Nat.card_congr (Equiv.subtypeEquiv e h), Nat.card_congr e]

theorem prob_fst [Finite Ω] [Finite Ω'] [Nonempty Ω'] (P : Ω → Prop) :
    prob (fun x : Ω × Ω' => P x.1) = prob P := by
  let e : {x : Ω × Ω' // P x.1} ≃ Subtype P × Ω' :=
    { toFun := fun x => (⟨x.val.1,x.property⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2),x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [prob, prob, Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
  have h : 0 < (Nat.card Ω' : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  exact mul_div_mul_right _ _ h.ne'

/-- Simultaneous relabelling of both indices of a symmetric matrix. -/
def relabel (e : κ ≃ ι) : Sample ι ≃ Sample κ where
  toFun A := sub A e
  invFun B := sub B e.symm
  left_inv A := sample_ext fun _ _ => by simp
  right_inv B := sample_ext fun _ _ => by simp

@[simp] theorem relabel_apply (e : κ ≃ ι) (A : Sample ι) (k l : κ) :
    relabel e A s(k,l) = A s(e k,e l) := rfl

theorem singular_relabel [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (A : Sample ι) : Singular (relabel e A) ↔ Singular A := by
  unfold Singular
  change (Matrix.submatrix (mat A) e e).det = 0 ↔ _
  rw [Matrix.det_submatrix_equiv_self]

theorem match_relabel (e : κ ≃ ι) (A : Sample ι) (k l : κ) (b : Bool) :
    Match k l b (relabel e A) ↔ Match (e k) (e l) b A := by
  unfold Match
  simp only [relabel_apply]
  symm
  exact e.surjective.forall

theorem repeated_relabel (e : κ ≃ ι) (A : Sample ι) :
    Repeated (relabel e A) ↔ Repeated A := by
  rw [repeated_iff_match, repeated_iff_match]
  constructor
  · rintro ⟨i,j,hij,b,h⟩
    exact ⟨e i,e j,e.injective.ne hij,b,(match_relabel _ _ _ _ _).mp h⟩
  · rintro ⟨i,j,hij,b,h⟩
    refine ⟨e.symm i,e.symm j,e.symm.injective.ne hij,b,?_⟩
    simpa only [match_relabel, Equiv.apply_symm_apply] using h

/-- Distinguish the first of `n+1` positions. -/
def firstEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  (Equiv.sumComm Unit (Fin n)).trans
    ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)

/-- Put a chosen position first and leave its complement as the other indices. -/
def pivotEquiv [DecidableEq ι] (i : ι) : Unit ⊕ Rest i ≃ ι :=
  (Equiv.sumComm Unit (Rest i)).trans
    ((Equiv.optionEquivSumPUnit (Rest i)).symm.trans (Equiv.optionSubtypeNe i))

@[simp] theorem pivotEquiv_left [DecidableEq ι] (i : ι) :
    pivotEquiv i (inl ()) = i := rfl

@[simp] theorem pivotEquiv_right [DecidableEq ι] (i : ι) (j : Rest i) :
    pivotEquiv i (inr j) = j.val := rfl

/-- Forget the first index. -/
def core (A : Sample (Unit ⊕ ι)) : Sample ι := sub A inr

@[simp] theorem core_apply (A : Sample (Unit ⊕ ι)) (k l : ι) :
    core A s(k,l) = A s(inr k,inr l) := rfl

/-- Append the given row, including its diagonal, as a new first position. -/
def border (B : Sample ι) (u : Unit ⊕ ι → Bool) : Sample (Unit ⊕ ι) :=
  Sym2.lift ⟨fun a b =>
    match a,b with
    | inl _, j => u j
    | k, inl _ => u k
    | inr k, inr l => B s(k,l), by
      intro a b
      cases a <;> cases b <;> first | rfl | exact congrArg B Sym2.eq_swap⟩

@[simp] theorem border_first (B : Sample ι) (u : Unit ⊕ ι → Bool) (a : Unit ⊕ ι) :
    border B u s(inl (),a) = u a := rfl

@[simp] theorem border_last (B : Sample ι) (u : Unit ⊕ ι → Bool) (a : Unit ⊕ ι) :
    border B u s(a,inl ()) = u a := by rw [Sym2.eq_swap, border_first]

@[simp] theorem border_inr (B : Sample ι) (u : Unit ⊕ ι → Bool) (i j : ι) :
    border B u s(inr i,inr j) = B s(i,j) := rfl

@[simp] theorem core_border (B : Sample ι) (u : Unit ⊕ ι → Bool) :
    core (border B u) = B := sample_ext fun _ _ => rfl

@[simp] theorem row_border (B : Sample ι) (u : Unit ⊕ ι → Bool) :
    row (inl ()) (border B u) = u := rfl

@[simp] theorem border_core (A : Sample (Unit ⊕ ι)) :
    border (core A) (row (inl ()) A) = A := by
  apply sample_ext
  intro a b
  cases a <;> cases b <;> first | rfl | exact congrArg A Sym2.eq_swap

/-- The first row and the remaining symmetric sample form a product. -/
def borderEquiv (ι : Type) : Sample (Unit ⊕ ι) ≃ Sample ι × (Unit ⊕ ι → Bool) where
  toFun A := (core A, row (inl ()) A)
  invFun p := border p.1 p.2
  left_inv := border_core
  right_inv p := by simp

end Bernoulli
