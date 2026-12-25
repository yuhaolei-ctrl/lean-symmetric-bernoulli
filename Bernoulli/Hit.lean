module

public import Bernoulli.Kernel

/-!
# Extending outside the image

For a symmetric matrix the image is orthogonal to the kernel. If the new
column pairs nontrivially with some kernel vector, the new kernel is the old
one intersected with a hyperplane, padded by zero. The diagonal bit is free.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Module

variable {ι : Type} [Fintype ι] {B : Sample ι} {u : Unit ⊕ ι → Bool}

/-- The new column has nonzero pairing with some vector in the old kernel. -/
def Hit (B : Sample ι) (u : Unit ⊕ ι → Bool) : Prop :=
  ∃ v ∈ nullSpace B, colVec (cross u) ⬝ᵥ v ≠ 0

/-- Restricted linear functional induced by the new column. -/
noncomputable def onKernel (B : Sample ι) (u : Unit ⊕ ι → Bool) : nullSpace B →ₗ[ℝ] ℝ where
  toFun v := colVec (cross u) ⬝ᵥ v.val
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem Hit.head_zero (h : Hit B u) {z : Unit ⊕ ι → ℝ} (hz : z ∈ nullSpace (border B u)) :
    z (inl ()) = 0 := by
  obtain ⟨v,hv,hd⟩ := h
  have ht := tail_mul B u z
  rw [mem_nullSpace.mp hz] at ht
  have e := congrArg (fun y => v ⬝ᵥ y) ht
  change v ⬝ᵥ (0 : ι → ℝ) = v ⬝ᵥ (_ + _) at e
  rw [dotProduct_zero, dotProduct_add, null_dot hv, add_zero, dotProduct_smul,
    smul_eq_mul, dotProduct_comm] at e
  exact (mul_eq_zero.mp e.symm).resolve_right hd

theorem Hit.tail_mem (h : Hit B u) {z : Unit ⊕ ι → ℝ}
    (hz : z ∈ nullSpace (border B u)) :
    tailVec z ∈ nullSpace B ∧ colVec (cross u) ⬝ᵥ tailVec z = 0 := by
  rw [← pad_mem, pad_of_head_zero (h.head_zero hz)]
  exact hz

/-- The kernel of the extension is an explicitly identified hyperplane
in the old kernel. -/
noncomputable def Hit.equiv (h : Hit B u) :
    nullSpace (border B u) ≃ₗ[ℝ] LinearMap.ker (onKernel B u) where
  toFun z := ⟨⟨tailVec z.val,(h.tail_mem z.property).1⟩,(h.tail_mem z.property).2⟩
  invFun v := ⟨pad v.val.val, pad_mem.mpr ⟨v.val.property,v.property⟩⟩
  left_inv z := Subtype.ext (pad_of_head_zero (h.head_zero z.property))
  right_inv v := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Hit.corank_drop (h : Hit B u) : corank (border B u) + 1 = corank B := by
  let f := onKernel B u
  have hp : 0 < finrank ℝ (LinearMap.range f) := by
    obtain ⟨v,hv,hd⟩ := h
    let w : nullSpace B := ⟨v,hv⟩
    exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f w,w,rfl⟩,fun he =>
      hd (congrArg (fun a : LinearMap.range f => a.val) he)⟩
  have hl := (LinearMap.range f).finrank_le
  rw [finrank_self] at hl
  have hone : finrank ℝ (LinearMap.range f) = 1 := by omega
  rw [corank, corank, h.equiv.finrank_eq, add_comm, ← hone]
  exact f.finrank_range_add_finrank_ker

theorem Hit.fresh (h : Hit B u) : Fresh B (cross u) := by
  obtain ⟨v,hv,h⟩ := h
  constructor
  · intro e
    rw [e] at h
    exact h (zero_dotProduct v)
  · intro i e
    rw [e] at h
    apply h
    have he : colVec (oldCol B i) = bits B i := by
      funext k
      exact bits_symm B k i
    rw [he]
    exact congrFun (mem_nullSpace.mp hv) i

theorem Hit.not_trivial (h : Hit B u) (ht : ¬TrivialRows B) :
    ¬TrivialRows (border B u) := by
  have hf := h.fresh
  rintro (⟨a,ha⟩ | ⟨a,b,hab,he⟩)
  · rcases a with ⟨⟨⟩⟩ | a
    · exact hf.1 (funext fun k => ha (inr k))
    · exact ht (Or.inl ⟨a,fun k => ha (inr k)⟩)
  · rcases a with ⟨⟨⟩⟩ | a <;> rcases b with ⟨⟨⟩⟩ | b
    · exact hab rfl
    · exact hf.2 b (funext fun k => (he (inr k)).trans (congrArg B Sym2.eq_swap))
    · exact hf.2 a (funext fun k => (he (inr k)).symm.trans (congrArg B Sym2.eq_swap))
    · exact ht (Or.inr ⟨a,b,fun e => hab (congrArg inr e),fun k => he (inr k)⟩)

theorem Hit.exceptional [DecidableEq ι] (h : Hit B u) (ht : ¬TrivialRows B)
    (hc : 2 ≤ corank B) : Exceptional (border B u) := by
  exact ⟨corank_pos.mp (by have := h.corank_drop; omega),h.not_trivial ht⟩

end Bernoulli
