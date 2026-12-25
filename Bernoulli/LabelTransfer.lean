module

public import Bernoulli.RowLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed representative tests every row with the same base labels
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Submodule

variable {D J : Type} [Fintype J] {X : I → J → ℤ} {v : I → D → ZMod q}
    {T K S : Finset I} {B A : Sample I} {b : ℝ}
variable [DecidableEq I] {z : I → D → ℤ}

omit [DecidableEq I] in
theorem row_transfer {a a' : J → D → ZMod q}
    (hb : basisRows X B T K)
    (ha : ∀ i ∈ K, liftForm a (realVec (tagRow X B i)) = liftForm a' (realVec (tagRow X B i)))
    (i : I) (hi : i ∈ T) :
    evalVec a (tagRow X B i) = evalVec a' (tagRow X B i) := by
  have ht : span ℝ (Set.range fun j : K => realVec (tagRow X B j.val)) ≤
      LinearMap.ker (liftForm a - liftForm a') := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (ha j.val j.property))
  exact lift_transfer (sub_eq_zero.mp (LinearMap.mem_ker.mp (ht (hb.2.2 i hi))))

theorem uniform_rows (h : Labeled X T K S b q z A) :
    ∃ v : I → D → ZMod q, Tested v S b ∧
      ∀ B : Sample I, Labeled X T K S b q z B →
        (∀ i ∈ K, row i B = row i A) → RowsAt T v 0 B := by
  obtain ⟨_,a,v,ha,hv,_,he⟩ := h
  refine ⟨v,hv,?_⟩
  rintro B ⟨hb,a',v',ha',_,hr,he'⟩ hh i hi
  have hq (j : I) (hj : j ∈ K) :
      liftForm a (realVec (tagRow X B j)) = liftForm a' (realVec (tagRow X B j)) := by
    rw [he' j hj,show tagRow X B j = tagRow X A j by rw [tagRow,tagRow,hh _ hj]]
    exact he j hj
  rw [← row_relation ha,row_transfer hb hq _ hi,row_relation ha']
  exact hr i hi

def Uses (P : Sample I → Prop) (H : Finset I) :=
  ∀ A B, (∀ i ∈ H, row i B = row i A) → P B → P A

omit [NeZero q] in
theorem labeled_uses : Uses (Labeled X T K S b q z) T := by
  rintro A B h ⟨hb,a,v,ha,hv,hr,he⟩
  have hk (j) (hj : j ∈ T) : tagRow X B j = tagRow X A j := by rw [tagRow,tagRow,h j hj]
  refine ⟨⟨hb.1,hb.2.1,?_⟩,a,v,ha,hv,?_,?_⟩
  · intro i hi
    rw [← hk i hi,show (fun j : K => realVec (tagRow X A j.val)) =
      (fun j : K => realVec (tagRow X B j.val)) from funext fun j => by rw [hk _ (hb.1 j.property)]]
    exact hb.2.2 i hi
  · intro i hi
    rw [← h i hi]
    exact hr i hi
  · intro j hj
    rw [← hk j (hb.1 hj)]
    exact he j hj

omit [Fintype I] in
theorem fixed_row {i : I} (h : i ∉ T) (hs : i ∉ S) (A : Sample I) (t : T → WordPair I) :
    row i (flipBlock T S ∅ t A) = row i A := by
  funext j
  have h1 : blockMask T S ∅ t i j = false := by simp [blockMask,h]
  have h2 : blockMask T S ∅ t j i = false := by
    by_cases hj : j ∈ T <;> simp [blockMask,hs,hj]
  simp only [row,flipBlock,mask_apply,h1,h2,Bool.xor_false,Bool.false_xor]

end Bernoulli.Spectrum
