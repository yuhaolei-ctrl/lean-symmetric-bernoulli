module

public import Bernoulli.PairLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Columns of bounded norm with integral quadratic value

An elementary first bound on the logarithm of the number of columns
in terms of the index left by a single cyclic generator.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Submodule Parity Bulk

variable {I J : Type} [Fintype I] [DecidableEq I] {n l u : ℕ}

def Branch (B : Sample I) (x : I → Bool) : Prop :=
  ¬BitSingular B ∧ Within B x ∧ Whole (quad B x)

noncomputable def branchCount (B : Sample I) := Nat.card {x // Branch B x}

theorem shortCols_le_branches (B : Sample I) : shortCols B ≤ branchCount B := by
  rw [branchCount,← sum_ind,shortCols]
  apply sum_le_sum
  intro x _
  by_cases ha : Admissible Fresh B x
  · by_cases hs : Short B x
    · obtain ⟨a,he⟩ := ha.2.2
      have hw : Whole (quad B x) := by rw [← he]; cases a <;> simp [bit,Whole]
      have hb : Branch B x := ⟨ha.1,Or.inl hs,hw⟩
      rw [ind_of_true ha,ind_of_true hb,ind_of_true hs,mul_one,one_mul]
      exact colWeight_le_one _ _
    rw [ind_of_false hs,mul_zero]
    exact ind_nonneg _
  rw [ind_of_false ha,zero_mul,zero_mul]
  exact ind_nonneg _

theorem branch_cap (B : Sample (Fin n)) : branchCount B ≤ 2^n := by
  have hh := Nat.card_le_card_of_injective (Subtype.val (p := Branch B)) Subtype.val_injective
  simpa [Nat.card_fun,branchCount] using hh

set_option maxHeartbeats 500000 in
theorem branch_test [Finite J] [Nonempty J] {B : Sample (Fin n)}
    (w : Window n l u) (hg : ¬GeometryFailure l u B)
    (v : Fin n → ℤ) (x : J → Fin n → Bool) (hi : Function.Injective x)
    (hx : ∀ i, Branch B (x i)) :
    totalLog J * 2^u < 2 * n + 3 * logIndex B v * 2^u := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have hB := (hx j).1
  let X := intCol ∘ x
  let L := span ℤ (Set.range X)
  have hc : Cleared B (cyclicIndex B v ^ 2) L := by
    apply clear_span hB
    rintro _ ⟨i,rfl⟩
    unfold X
    rw [Function.comp_apply,dual_self]
    exact (hx i).2.2
  have hX (i : J) : X i ∈ L := subset_span ⟨i,rfl⟩
  obtain ⟨S,hs,hl,he⟩ := integral_slice hB v hc X hX
  have : Nonempty S := hs.to_subtype
  have hm : IntegralDifferences B (x ∘ (Subtype.val : S → J)) := by
    intro i j k
    simp only [Function.comp_apply,← dual_difference]
    exact he i.val i.property k.val k.property (X j.val - X k.val) (L.sub_mem (hX j.val) (hX k.val))
  have ht := cluster_bound (J := S) (x := fun i : S => x i.val) w hB hg
    (hi.comp Subtype.val_injective) (fun i => (hx i.val).2.1) hm
  change sizeLog S * 2^u < 2*n at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2^u)]

theorem simple_branch {B : Sample (Fin n)}
    (w : Window n l u) (hg : ¬GeometryFailure l u B) (hB : ¬BitSingular B)
    (v : Fin n → ℤ) :
    Real.log (branchCount B:ℝ) * 2^u < 2 * n + 3 * logIndex B v * 2^u := by
  have : Nonempty (Subtype (Branch B)) := by
    let x : Fin n → Bool := fun _ => false
    have hx : colVec x = 0 := by ext i; simp [colVec,x,bit]
    have hq : solveCol B x = 0 := by rw [solveCol,hx,mulVec_zero]
    refine ⟨⟨x,hB,?_,?_⟩⟩
    · left
      rw [Short,hq]
      simp only [energy,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
        sum_const_zero,add_zero]
      linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n))]
    · rw [quad,hx,zero_dotProduct]
      exact Whole.zero
  exact branch_test w hg v (Subtype.val (p := Branch B)) Subtype.val_injective Subtype.property

end Bernoulli
