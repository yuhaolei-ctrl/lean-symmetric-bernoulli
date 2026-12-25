module

public import Bernoulli.Transport
import Mathlib.Tactic.Ring

/-!
# Switching signs without changing the event of interest

Multiplying by a common sign and conjugating by a diagonal sign matrix
preserves singularity and signed row equalities. Given the original first
row the action on the remaining bits is an involution.
-/

@[expose] public section

namespace Bernoulli

open Sum Matrix

variable {ι : Type}

/-- Multiply by the common sign `c` and switch row and column `i` by `u i`. -/
def switch (u : ι → Bool) (c : Bool) (A : Sample ι) : Sample ι :=
  Sym2.lift ⟨fun i j => c ^^ (u i ^^ u j) ^^ A s(i,j), by
    intro i j
    dsimp only
    rw [Bool.xor_comm (u i), Sym2.eq_swap]⟩

@[simp] theorem switch_apply (u : ι → Bool) (c : Bool) (A : Sample ι) (i j : ι) :
    switch u c A s(i,j) = (c ^^ (u i ^^ u j) ^^ A s(i,j)) := rfl

@[simp] theorem switch_switch (u : ι → Bool) (c : Bool) (A : Sample ι) :
    switch u c (switch u c A) = A := by
  apply sample_ext
  intro i j
  simp only [switch_apply, ← Bool.xor_assoc (c ^^ (u i ^^ u j)) (c ^^ (u i ^^ u j)),
    Bool.xor_self, Bool.false_xor]

theorem sign_ne_zero (c : Bool) : sign c ≠ 0 := by
  cases c <;> simp

theorem mat_switch [DecidableEq ι] [Fintype ι] (u : ι → Bool) (c : Bool) (A : Sample ι) :
    mat (switch u c A) = sign c •
      (diagonal (sign ∘ u) * mat A * diagonal (sign ∘ u)) := by
  ext i j
  rw [mat_entry, switch_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul, mat_entry]
  simp only [Function.comp_apply, sign_mul]
  ring

theorem singular_switch [DecidableEq ι] [Fintype ι] (u : ι → Bool) (c : Bool) (A : Sample ι) :
    Singular (switch u c A) ↔ Singular A := by
  have h : (diagonal (sign ∘ u)).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => sign_ne_zero _
  unfold Singular
  rw [mat_switch, det_smul, det_mul, det_mul]
  simp only [mul_eq_zero, pow_ne_zero _ (sign_ne_zero c), h, false_or, or_false]

private theorem xor_switch_row (a b c d e x : Bool) :
    (c ^^ (a ^^ d) ^^ (e ^^ x)) = (a ^^ b ^^ e ^^ (c ^^ (b ^^ d) ^^ x)) := by
  rw [show (a ^^ b ^^ e ^^ (c ^^ (b ^^ d) ^^ x)) =
    (b ^^ b ^^ (c ^^ (a ^^ d) ^^ (e ^^ x))) from by
        simp only [Bool.xor_comm, Bool.xor_left_comm]]
  simp

theorem Repeated.switching {A : Sample ι} (h : Repeated A) (u : ι → Bool) (c : Bool) :
    Repeated (switch u c A) := by
  obtain ⟨i,j,hij,b,g⟩ := repeated_iff_match.mp h
  refine repeated_iff_match.mpr ⟨i,j,hij,u i ^^ u j ^^ b,?_⟩
  intro k
  rw [switch_apply, switch_apply, g k]
  exact xor_switch_row _ _ _ _ _ _

theorem repeated_switch (u : ι → Bool) (c : Bool) (A : Sample ι) :
    Repeated (switch u c A) ↔ Repeated A :=
  ⟨fun h => by simpa only [switch_switch] using h.switching u c, fun h => h.switching _ _⟩

/-- The first row, including the first diagonal bit. -/
def headRow (A : Sample (Unit ⊕ ι)) : Unit ⊕ ι → Bool := row (inl ()) A

/-- Remaining bits after making the first row and column positive. -/
def normalize (A : Sample (Unit ⊕ ι)) : Sample ι :=
  switch (headRow A ∘ inr) (headRow A (inl ())) (core A)

theorem normalize_eq (A : Sample (Unit ⊕ ι)) :
    switch (headRow A) (headRow A (inl ())) A =
      border (normalize A) (fun _ => false) := by
  have he (t : Unit ⊕ ι) :
      switch (headRow A) (headRow A (inl ())) A s(inl (),t) = false := by
    rw [switch_apply, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    exact Bool.xor_self _
  apply sample_ext
  intro i j
  cases i with
  | inl i => exact he j
  | inr i =>
    cases j with
    | inl j => rw [Sym2.eq_swap]; exact he _
    | inr j => rfl

/-- The original first row is independent of the normalized core. -/
def normalizeEquiv (ι : Type) :
    Sample (Unit ⊕ ι) ≃ Sample ι × (Unit ⊕ ι → Bool) where
  toFun A := (normalize A, headRow A)
  invFun p := border (switch (p.2 ∘ inr) (p.2 (inl ())) p.1) p.2
  left_inv A := by
    change border (switch (headRow A ∘ inr) (headRow A (inl ())) (normalize A))
      (headRow A) = A
    rw [normalize, switch_switch, headRow, border_core]
  right_inv p := by
    rcases p with ⟨B,u⟩
    simp [normalize, headRow]

theorem prob_normalize [Finite ι] (P : Sample ι → Prop) :
    prob (fun A : Sample (Unit ⊕ ι) => P (normalize A)) = prob P := by
  exact (prob_equiv (normalizeEquiv ι) (Q := fun x => P x.1) (fun _ => Iff.rfl)).trans
    (prob_fst P)

end Bernoulli
