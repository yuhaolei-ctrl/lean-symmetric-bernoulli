module

public import Bernoulli.Model
import Mathlib.Tactic.NormNum

/-!
# Exposing a row

A symmetric sample splits into an arbitrary row (including its diagonal)
and an independent principal submatrix. This also gives a convenient
cardinality identity for deletion at a prescribed index.
-/

@[expose] public section

namespace Bernoulli

variable {ι κ : Type}

theorem sign_mul (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

theorem sign_injective : Function.Injective sign := by
  intro a b hab
  cases a <;> cases b <;> norm_num [sign] at *

@[simp] theorem mat_entry (ω : Sample ι) (i j : ι) :
    mat ω i j = sign (ω s(i,j)) := rfl

theorem mat_symm (ω : Sample ι) (i j : ι) : mat ω i j = mat ω j i := by
  rw [mat_entry, mat_entry, Sym2.eq_swap]

theorem sample_ext {A B : Sample ι} (h : ∀ i j, A s(i,j) = B s(i,j)) : A = B :=
  funext fun e => Sym2.inductionOn e h

theorem card_sample (ι : Type) [Finite ι] :
    Nat.card (Sample ι) = 2 ^ (Nat.card ι + 1).choose 2 := by
  rw [Sample, Nat.card_fun, Sym2.natCard]
  simp

/-- Restriction (also useful for relabelling). -/
def sub (A : Sample ι) (f : κ → ι) : Sample κ := A ∘ Sym2.map f

@[simp] theorem sub_apply (A : Sample ι) (f : κ → ι) (k l : κ) :
    sub A f s(k,l) = A s(f k,f l) := rfl

/-- The complement of one index. -/
abbrev Rest (i : ι) := {j : ι // j ≠ i}

/-- Delete row and column `i`. -/
def erase (i : ι) (A : Sample ι) : Sample (Rest i) := sub A Subtype.val

@[simp] theorem erase_apply (i : ι) (A : Sample ι) (k l : Rest i) :
    erase i A s(k,l) = A s(k.val,l.val) := rfl

/-- Expose one row. -/
def row (i : ι) (A : Sample ι) : ι → Bool := fun k => A s(i,k)

variable [DecidableEq ι]

/-- Restore the specified row and its transpose to a smaller sample. -/
def restore (i : ι) (B : Sample (Rest i)) (u : ι → Bool) : Sample ι :=
  Sym2.lift ⟨fun k l =>
    if h : k = i then u l else
    if g : l = i then u k else B s(⟨k,h⟩,⟨l,g⟩), by
      intro k l
      by_cases h : k = i
      · subst k
        by_cases g : l = i
        · subst l
          simp
        · simp [g]
      · by_cases g : l = i
        · simp [h,g]
        · simp only [dite_eq_right h, dite_eq_right g]
          rw [Sym2.eq_swap]⟩

@[simp] theorem restore_row (i : ι) (B : Sample (Rest i)) (u : ι → Bool) (k : ι) :
    restore i B u s(i,k) = u k := by simp [restore]

@[simp] theorem restore_col (i : ι) (B : Sample (Rest i)) (u : ι → Bool) (k : ι) :
    restore i B u s(k,i) = u k := by rw [Sym2.eq_swap, restore_row]

theorem restore_ne (i : ι) (B : Sample (Rest i)) (u : ι → Bool)
    {k l : ι} (h : k ≠ i) (g : l ≠ i) :
    restore i B u s(k,l) = B s(⟨k,h⟩,⟨l,g⟩) := by simp [restore, h, g]

@[simp] theorem erase_restore (i : ι) (B : Sample (Rest i)) (u : ι → Bool) :
    erase i (restore i B u) = B := by
  apply sample_ext
  intro k l
  exact restore_ne i B u k.property l.property

@[simp] theorem row_restore (i : ι) (B : Sample (Rest i)) (u : ι → Bool) :
    row i (restore i B u) = u := funext (restore_row i B u)

@[simp] theorem restore_erase (i : ι) (A : Sample ι) :
    restore i (erase i A) (row i A) = A := by
  apply sample_ext
  intro k l
  by_cases h : k = i
  · subst k
    rw [restore_row]
    rfl
  by_cases g : l = i
  · subst l
    rw [Sym2.eq_swap, restore_row]
    rfl
  rw [restore_ne _ _ _ h g]
  rfl

/-- A uniform sample is a uniform smaller sample and a uniform row. -/
def splitRow (i : ι) : Sample ι ≃ Sample (Rest i) × (ι → Bool) where
  toFun A := (erase i A, row i A)
  invFun p := restore i p.1 p.2
  left_inv := restore_erase i
  right_inv := by rintro ⟨B,u⟩; simp

omit [DecidableEq ι] in
theorem card_split [Finite ι] (i : ι) :
    Nat.card (Sample ι) = Nat.card (Sample (Rest i)) * 2 ^ Nat.card ι := by
  classical
  rw [Nat.card_congr (splitRow i), Nat.card_prod, Nat.card_fun (α := ι) (β := Bool)]
  simp

omit [DecidableEq ι] in
theorem card_rest [Finite ι] (i : ι) : Nat.card (Rest i) = Nat.card ι - 1 := by
  classical
  let := Fintype.ofFinite ι
  unfold Rest
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x => x = i)]
  simp

end Bernoulli
