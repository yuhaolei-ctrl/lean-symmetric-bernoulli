module

public import Bernoulli.LiftValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recording a real basis for the equations on a block of rows
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Submodule Module

variable {D J : Type} [Fintype J] {X : I → J → ℤ} {v : I → D → ZMod q}
    {T K S : Finset I} {B A : Sample I} {b : ℝ}

def tagRow (X : I → J → ℤ) (A : Sample I) (i : I) :=
  ∑ j ∈ univ.filter (row i A · = true), X j

omit [Fintype J] in
theorem tagRow_bound (h : SmallTags X) (A : Sample I) (i : I) (j : J) :
    |tagRow X A i j| ≤ (Fintype.card I : ℤ) := by
  rw [tagRow,Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun k _ => h k j).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_univ _

omit [NeZero q] in
theorem row_relation {a : J → D → ZMod q} (h : ∀ i, evalVec a (X i) = v i)
    (A : Sample I) (i : I) : evalVec a (tagRow X A i) = walk v univ (row i A) := by
  rw [tagRow,eval_relations X h,sum_filter]
  exact sum_congr rfl fun _ _ => rfl

def basisRows (X : I → J → ℤ) (A : Sample I) (T K : Finset I) : Prop :=
  K ⊆ T ∧ #K ≤ Fintype.card J ∧
    ∀ i ∈ T, realVec (tagRow X A i) ∈
      span ℝ (Set.range fun j : K => realVec (tagRow X A j.val))

theorem basisRows_exists (X : I → J → ℤ) (A : Sample I) (T : Finset I) :
    ∃ K, basisRows X A T K := by
  classical
  let b := fun i : T => realVec (tagRow X A i.val)
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℝ b
  let := hi.finite
  let := Fintype.ofFinite κ
  let K := univ.image (fun j => (a j).val)
  have hk := hi.fintype_card_le_finrank
  rw [finrank_pi] at hk
  refine ⟨K,?_,card_image_le.trans ((card_univ.le).trans hk),?_⟩
  · intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (a j).property
  · intro i h
    have hx : realVec (tagRow X A i) ∈ span ℝ (Set.range b) :=
      subset_span ⟨⟨i,h⟩,rfl⟩
    rw [← hs] at hx
    refine (span_mono (R := ℝ) ?_) hx
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨(a j).val,mem_image_of_mem _ (mem_univ j)⟩,rfl⟩

variable [DecidableEq I]

def Labeled (X : I → J → ℤ) (T K S : Finset I) (b : ℝ) (q : ℕ)
    (z : I → D → ℤ) (A : Sample I) : Prop :=
  basisRows X A T K ∧ ∃ a : J → D → ZMod q, ∃ v : I → D → ZMod q,
    (∀ i, evalVec a (X i) = v i) ∧ Tested v S b ∧ RowsAt T v 0 A ∧
    ∀ i ∈ K, liftForm a (realVec (tagRow X A i)) = (q:ℝ) • realVec (z i)

def SmallLabel (J : Type) [Fintype J] (z : I → D → ℤ) :=
  ∀ i d, |z i d| ≤ (Fintype.card J:ℤ) * Fintype.card I

theorem make_labels (hx : SmallTags X) (hr : Represents X v)
    (ht : Tested v S b) (h : Equations v 0 B) (T : Finset I) :
    ∃ K : Finset I, ∃ z : I → D → ℤ, SmallLabel J z ∧ Labeled X T K S b q z B := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨K,hk⟩ := basisRows_exists X B T
  have he (i : I) : evalVec a (tagRow X B i) = 0 := (row_relation ha B i).trans (h i)
  choose z hz hle using fun i => lift_record (tagRow_bound hx B i) (he i)
  exact ⟨K,z,hz,hk,a,v,ha,ht,fun i _ => h i,fun i _ => hle i⟩

end Bernoulli.Spectrum
