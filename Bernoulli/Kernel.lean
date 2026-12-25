module

public import Bernoulli.Extensions
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Kernels and exposing a coordinate

Linear-algebraic facts used both when a row is deleted and when a column
outside the image is adjoined.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Module

/-- Real null space of the zero-one matrix. -/
noncomputable def nullSpace {ι : Type} [Fintype ι] (B : Sample ι) :
    Submodule ℝ (ι → ℝ) := LinearMap.ker (bits B).mulVecLin

/-- Real corank of the zero-one matrix. -/
noncomputable def corank {ι : Type} [Fintype ι] (B : Sample ι) : ℕ :=
  Module.finrank ℝ (nullSpace B)

/-- Probability of nontrivial singularity with corank exactly one. -/
noncomputable def simpleProb (n : ℕ) : ℝ :=
  prob (fun B : Sample (Fin n) => Exceptional B ∧ corank B = 1)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : Sample ι}

@[simp] theorem mem_nullSpace {v : ι → ℝ} :
    v ∈ nullSpace B ↔ bits B *ᵥ v = 0 := Iff.rfl

theorem rank_add_corank (B : Sample ι) :
    (bits B).rank + corank B = Fintype.card ι := by
  exact (bits B).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi ℝ)

theorem corank_le (B : Sample ι) : corank B ≤ Fintype.card ι := by
  have := rank_add_corank B
  omega

theorem corank_pos [DecidableEq ι] : 0 < corank B ↔ BitSingular B := by
  rw [BitSingular, ← Matrix.exists_mulVec_eq_zero_iff, corank,
    finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v.val,fun e => hv (Subtype.ext e),v.property⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨⟨v,h⟩,fun e => hv (congrArg (fun u : nullSpace B => u.val) e)⟩

omit [Fintype ι] [Fintype κ] in
theorem bits_relabel (e : κ ≃ ι) (B : Sample ι) :
    bits (relabel e B) = (bits B).submatrix e e := rfl

theorem corank_relabel (e : κ ≃ ι) (B : Sample ι) :
    corank (relabel e B) = corank B := by
  have h := rank_add_corank (relabel e B)
  rw [bits_relabel, Matrix.rank_submatrix, Fintype.card_congr e] at h
  exact Nat.add_left_cancel (h.trans (rank_add_corank B).symm)

omit [Fintype ι] [Fintype κ] in
theorem trivial_relabel (e : κ ≃ ι) (B : Sample ι) :
    TrivialRows (relabel e B) ↔ TrivialRows B := by
  rw [← repeated_border, ← repeated_border]
  let e' := Equiv.sumCongr (Equiv.refl Unit) e
  have he : border (relabel e B) (fun _ => false) =
      relabel e' (border B (fun _ => false)) := by
    apply sample_ext
    intro i j
    cases i <;> cases j <;> rfl
  rw [he, repeated_relabel]

theorem exceptional_relabel [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (B : Sample ι) :
    Exceptional (relabel e B) ↔ Exceptional B := by
  simp only [Exceptional, ← corank_pos, corank_relabel, trivial_relabel]

/-- Coordinates other than the distinguished one. -/
def tailVec (v : Unit ⊕ ι → ℝ) : ι → ℝ := fun i => v (inr i)

/-- Extend by a zero in the distinguished position. -/
def pad (v : ι → ℝ) : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 0) v

omit [Fintype ι] in
@[simp] theorem pad_head (v : ι → ℝ) : pad v (inl ()) = 0 := rfl
omit [Fintype ι] in
@[simp] theorem pad_tail (v : ι → ℝ) (i : ι) : pad v (inr i) = v i := rfl
omit [Fintype ι] in
@[simp] theorem tail_pad (v : ι → ℝ) : tailVec (pad v) = v := rfl

omit [Fintype ι] in
theorem pad_of_head_zero {v : Unit ⊕ ι → ℝ} (h : v (inl ()) = 0) :
    pad (tailVec v) = v := by
  funext i
  rcases i with ⟨⟨⟩⟩ | i
  · exact h.symm
  · rfl

theorem head_mul (B : Sample ι) (u : Unit ⊕ ι → Bool) (v : Unit ⊕ ι → ℝ) :
    (bits (border B u) *ᵥ v) (inl ()) =
      bit (u (inl ())) * v (inl ()) + colVec (cross u) ⬝ᵥ tailVec v := by
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

theorem tail_mul (B : Sample ι) (u : Unit ⊕ ι → Bool) (v : Unit ⊕ ι → ℝ) :
    tailVec (bits (border B u) *ᵥ v) =
      v (inl ()) • colVec (cross u) + bits B *ᵥ tailVec v := by
  funext i
  change (bits (border B u) *ᵥ v) (inr i) = _
  unfold mulVec dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm (v (inl ()))]
  rfl

omit [Fintype ι] in
theorem bits_symmetric (B : Sample ι) : (bits B)ᵀ = bits B :=
  Matrix.ext fun i j => bits_symm B j i

theorem null_dot {v : ι → ℝ} (hv : v ∈ nullSpace B) (w : ι → ℝ) :
    v ⬝ᵥ bits B *ᵥ w = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, bits_symmetric, mem_nullSpace.mp hv,
    zero_dotProduct]

theorem pad_mem {v : ι → ℝ} {u : Unit ⊕ ι → Bool} :
    pad v ∈ nullSpace (border B u) ↔
      v ∈ nullSpace B ∧ colVec (cross u) ⬝ᵥ v = 0 := by
  rw [mem_nullSpace, mem_nullSpace]
  constructor
  · intro h
    have hh := congrFun h (inl ())
    have ht := congrArg tailVec h
    rw [tail_mul, pad_head, zero_smul, zero_add, tail_pad] at ht
    rw [head_mul, pad_head, mul_zero, zero_add, tail_pad] at hh
    exact ⟨ht,hh⟩
  · rintro ⟨hv,h⟩
    funext i
    rcases i with ⟨⟨⟩⟩ | i
    · rw [head_mul, pad_head, mul_zero, zero_add, tail_pad, h]
      rfl
    · change tailVec (bits (border B u) *ᵥ pad v) i = 0
      rw [tail_mul, pad_head, zero_smul, zero_add, tail_pad, hv]
      rfl

end Bernoulli
