module

public import Bernoulli.Bits
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Singular extensions of an invertible bit matrix

For a fixed column `x` there is at most one diagonal bit making an extension
singular. Its value is `xᵀ B⁻¹ x`. Trivial extensions are precisely the zero
column and the columns already present in the core.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum

/-- The real zero-one vector given by a bit string. -/
def colVec {ι : Type} (x : ι → Bool) : ι → ℝ := fun i => bit (x i)

/-- Coordinates of the new column in the basis given by the old columns.
Used with the explicit condition that the core is invertible. -/
noncomputable def solveCol {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) (x : ι → Bool) : ι → ℝ := (bits B)⁻¹ *ᵥ colVec x

/-- The required diagonal entry for a singular extension of an invertible core. -/
noncomputable def quad {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Sample ι) (x : ι → Bool) : ℝ := colVec x ⬝ᵥ solveCol B x

/-- A new diagonal bit and a cross column, considered as one row. -/
def pack {ι : Type} (a : Bool) (x : ι → Bool) : Unit ⊕ ι → Bool :=
  Sum.elim (fun _ => a) x

/-- Delete the diagonal bit from an exposed row. -/
def cross {ι : Type} (u : Unit ⊕ ι → Bool) (i : ι) : Bool := u (Sum.inr i)

variable {ι : Type}

@[simp] theorem cross_pack (a : Bool) (x : ι → Bool) : cross (pack a x) = x := rfl

@[simp] theorem pack_cross (u : Unit ⊕ ι → Bool) : pack (u (inl ())) (cross u) = u := by
  funext i
  cases i <;> rfl

theorem bits_border (B : Sample ι) (u : Unit ⊕ ι → Bool) :
    bits (border B u) = fromBlocks
      (of fun _ _ : Unit => bit (u (inl ())))
      (of fun _ i => colVec (cross u) i)
      (of fun i _ => colVec (cross u) i) (bits B) := by
  ext a b
  cases a <;> cases b <;> rfl

variable [Fintype ι] [DecidableEq ι]
variable {B : Sample ι} {u : Unit ⊕ ι → Bool}

theorem bit_border_det (hB : ¬ BitSingular B) (u : Unit ⊕ ι → Bool) :
    (bits (border B u)).det = (bits B).det * (bit (u (inl ())) - quad B (cross u)) := by
  let := invertibleOfIsUnitDet (bits B) (isUnit_iff_ne_zero.mpr hB)
  rw [bits_border, det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_unique (n := Unit), Matrix.sub_apply,
    of_apply, quad, solveCol, dotProduct_mulVec]
  rfl

theorem bit_border_singular (hB : ¬ BitSingular B) :
    BitSingular (border B u) ↔ bit (u (inl ())) = quad B (cross u) := by
  rw [BitSingular, bit_border_det hB, mul_eq_zero, sub_eq_zero]
  exact or_iff_right hB

theorem diagonal_unique {a b : Bool} {x : ι → Bool} (hB : ¬ BitSingular B)
    (ha : BitSingular (border B (pack a x))) (hb : BitSingular (border B (pack b x))) :
    a = b := bit_injective <| ((bit_border_singular hB).mp ha).trans
      ((bit_border_singular hB).mp hb).symm

theorem solveCol_eq (hB : ¬ BitSingular B) (x : ι → Bool) :
    bits B *ᵥ solveCol B x = colVec x := by
  rw [solveCol, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), one_mulVec]

theorem solveCol_unique (hB : ¬ BitSingular B) {x : ι → Bool} {v : ι → ℝ}
    (hv : bits B *ᵥ v = colVec x) : v = solveCol B x := by
  rw [solveCol, ← hv, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mulVec]

/-- A column already present in the core, in Boolean coordinates. -/
def oldCol (B : Sample ι) (i j : ι) : Bool := B s(j,i)

theorem solveCol_old (hB : ¬ BitSingular B) (i : ι) :
    solveCol B (oldCol B i) = Pi.single i 1 := by
  symm
  apply solveCol_unique hB
  rw [mulVec_single_one]
  rfl

theorem quad_old (hB : ¬ BitSingular B) (i : ι) : quad B (oldCol B i) = bit (B s(i,i)) := by
  rw [quad, solveCol_old hB, dotProduct_single, mul_one]
  rfl

@[simp] theorem quad_zero (B : Sample ι) : quad B (fun _ => false) = 0 := by
  have h : colVec (fun _ : ι => false) = 0 := rfl
  rw [quad, h, zero_dotProduct]

theorem oldCol_trivial (hB : ¬ BitSingular B) (hu : BitSingular (border B u))
    (i : ι) (hi : cross u = oldCol B i) : TrivialRows (border B u) := by
  have h := (bit_border_singular hB).mp hu
  rw [hi, quad_old hB] at h
  have he := bit_injective h
  have hx (k : ι) : u (inr k) = B s(k,i) := congrFun hi k
  right
  refine ⟨inl (),inr i,by simp,?_⟩
  rintro (⟨⟨⟩⟩ | j)
  · rw [border_first, border_last, he, hx]
  · rw [border_first, border_inr, hx, Sym2.eq_swap]

theorem zeroCol_trivial (hB : ¬ BitSingular B) (hu : BitSingular (border B u))
    (hz : cross u = fun _ => false) : TrivialRows (border B u) := by
  have h := (bit_border_singular hB).mp hu
  rw [hz, quad_zero] at h
  left
  refine ⟨inl (),?_⟩
  rintro (⟨⟨⟩⟩|k)
  · exact bit_injective h
  · exact congrFun hz k

theorem TrivialRows.bitSingular (h : TrivialRows B) : BitSingular B := by
  rcases h with ⟨i,h⟩ | ⟨i,j,hij,h⟩
  · exact det_eq_zero_of_row_eq_zero i (fun j => by simp [h])
  · exact det_zero_of_row_eq hij (funext fun k => by simp [h])

/-- Exclude zero and the original columns. -/
def Fresh (B : Sample ι) (x : ι → Bool) : Prop :=
  x ≠ (fun _ => false) ∧ ∀ i, x ≠ oldCol B i

theorem trivial_or_fresh (hB : ¬ BitSingular B) (hu : TrivialRows (border B u)) :
    ¬ Fresh B (cross u) := by
  intro hf
  rcases hu with ⟨a,h⟩ | ⟨a,b,hab,h⟩
  · rcases a with ⟨⟨⟩⟩ | a
    · exact hf.1 (funext fun k => h (inr k))
    · exact hB (TrivialRows.bitSingular (Or.inl ⟨a,fun k => h (inr k)⟩))
  · rcases a with ⟨⟨⟩⟩ | a <;> rcases b with ⟨⟨⟩⟩ | b
    · exact hab rfl
    · apply hf.2 b
      funext k
      exact (h (inr k)).trans (congrArg B Sym2.eq_swap)
    · apply hf.2 a
      funext k
      exact (h (inr k)).symm.trans (congrArg B Sym2.eq_swap)
    · exact hB (TrivialRows.bitSingular
        (Or.inr ⟨a,b,fun e => hab (congrArg inr e),fun k => h (inr k)⟩))

theorem exceptional_border (hB : ¬ BitSingular B) :
    Exceptional (border B u) ↔ bit (u (inl ())) = quad B (cross u) ∧ Fresh B (cross u) := by
  constructor
  · rintro ⟨hs,ht⟩
    exact ⟨(bit_border_singular hB).mp hs,fun e => ht (zeroCol_trivial hB hs e),
      fun i e => ht (oldCol_trivial hB hs i e)⟩
  · rintro ⟨h,hf⟩
    exact ⟨(bit_border_singular hB).mpr h,fun ht => trivial_or_fresh hB ht hf⟩

end Bernoulli
