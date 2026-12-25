module

public import Bernoulli.Switch
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum

/-!
# Passing to symmetric zero-one matrices

After switching, subtract the first row from each later row. The Schur
complement of the top left entry is −2 times the smaller bit matrix.
A signed repetition is exactly a zero or repeated row of that matrix.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum

/-- Read a bit as the real number 0 or 1. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- A real symmetric zero-one matrix, including its random diagonal. -/
def bits {ι : Type} (B : Sample ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => bit (B s(i,j))

/-- The matrix in the zero-one model has a zero row or two equal rows. -/
def TrivialRows {ι : Type} (B : Sample ι) : Prop :=
  (∃ i, ∀ j, B s(i,j) = false) ∨
  ∃ i j, i ≠ j ∧ ∀ k, B s(i,k) = B s(j,k)

/-- Singularity in the zero-one model. -/
def BitSingular {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) : Prop :=
  (bits B).det = 0

/-- The nontrivial singular event in the zero-one model. -/
def Exceptional {ι : Type} [Fintype ι] [DecidableEq ι] (B : Sample ι) : Prop :=
  BitSingular B ∧ ¬TrivialRows B

variable {ι : Type}

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

theorem bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp

@[simp] theorem bits_apply (B : Sample ι) (i j : ι) :
    bits B i j = bit (B s(i,j)) := rfl

theorem bits_symm (B : Sample ι) (i j : ι) : bits B i j = bits B j i := by
  rw [bits_apply, bits_apply, Sym2.eq_swap]

theorem bit_sign (b : Bool) : sign b - 1 = -2 * bit b := by
  cases b <;> norm_num

theorem border_mat (B : Sample ι) :
    mat (border B (fun _ => false)) =
      fromBlocks (1 : Matrix Unit Unit ℝ) (of fun _ _ => (1 : ℝ))
        (of fun _ _ => (1 : ℝ)) (mat B) := by
  ext a b
  rcases a with ⟨⟨⟩⟩ | a <;> rcases b with ⟨⟨⟩⟩ | b <;> simp

theorem border_det [Fintype ι] [DecidableEq ι] (B : Sample ι) :
    (mat (border B (fun _ => false))).det = (-2 : ℝ) ^ Fintype.card ι * (bits B).det := by
  rw [border_mat, det_fromBlocks_one₁₁, ← det_smul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, bit_sign]

theorem repeated_border (B : Sample ι) :
    Repeated (border B (fun _ => false)) ↔ TrivialRows B := by
  rw [repeated_iff_match]
  constructor
  · rintro ⟨i,j,hij,b,h⟩
    have hb := h (inl ())
    simp only [border_last, Bool.xor_false] at hb
    subst b
    rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j
    · exact (hij rfl).elim
    · left
      exact ⟨j,fun k => by simpa using (h (inr k)).symm⟩
    · left
      exact ⟨i,fun k => by simpa using h (inr k)⟩
    · right
      exact ⟨i,j,fun e => hij (congrArg inr e), fun k => by simpa using h (inr k)⟩
  · rintro (⟨i,h⟩ | ⟨i,j,hij,h⟩)
    · refine ⟨inr i,inl (),by simp,false,?_⟩
      rintro (⟨⟨⟩⟩|k) <;> simp [h]
    · refine ⟨inr i,inr j,by simpa using hij,false,?_⟩
      rintro (⟨⟨⟩⟩|k) <;> simp [h]

theorem repeated_normalize (A : Sample (Unit ⊕ ι)) :
    Repeated A ↔ TrivialRows (normalize A) := by
  rw [← repeated_switch (headRow A) (headRow A (inl ())) A, normalize_eq, repeated_border]

theorem singular_normalize [Fintype ι] [DecidableEq ι] (A : Sample (Unit ⊕ ι)) :
    Singular A ↔ BitSingular (normalize A) := by
  rw [← singular_switch (headRow A) (headRow A (inl ())) A, normalize_eq]
  unfold Singular BitSingular
  rw [border_det, mul_eq_zero]
  simp

/-- Exact probability identity after removing one index, with the diagonal
and the rest of the first row fully accounted for. -/
theorem singular_bit_prob (n : ℕ) :
    p (n+1) = prob (BitSingular (ι := Fin n)) := by
  rw [p, ← prob_normalize (BitSingular (ι := Fin n))]
  apply prob_equiv (relabel (firstEquiv n))
  intro A
  rw [← singular_normalize, singular_relabel]

/-- Removing signed repetitions in the sign model removes zero and repeated
rows in the bit model. -/
theorem residual_bit_prob (n : ℕ) :
    r (n+1) = prob (Exceptional (ι := Fin n)) := by
  rw [r, ← prob_normalize (Exceptional (ι := Fin n))]
  apply prob_equiv (relabel (firstEquiv n))
  intro A
  rw [Exceptional, ← singular_normalize, ← repeated_normalize,
    singular_relabel, repeated_relabel]

end Bernoulli
