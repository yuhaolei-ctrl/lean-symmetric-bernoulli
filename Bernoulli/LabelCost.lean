module

public import Bernoulli.BlockLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the choices of a basis and its integer labels
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D J : Type} [Fintype J] {X : I → J → ℤ} {v : I → D → ZMod q}
    {T K S : Finset I} {B A : Sample I} {b : ℝ}
variable [DecidableEq I] {z : I → D → ℤ}

variable [Fintype D] [DecidableEq D]

def records (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :
    Finset (Finset I × (I → D → ℤ)) :=
  univ ×ˢ Fintype.piFinset (fun _ : I =>
    Fintype.piFinset (fun _ : D => Bernoulli.box ((Fintype.card I)^2)))

noncomputable def recordCost (n h : ℕ) : ℝ :=
  (2:ℝ)^n * (2*(n:ℝ)^2+1)^(h*n)

theorem records_card (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :
    (#(records I D):ℝ) = recordCost (Fintype.card I) (Fintype.card D) := by
  simp [records,Fintype.card_piFinset,recordCost,pow_mul]

theorem mem_records (hn : Fintype.card J ≤ Fintype.card I)
    (hz : SmallLabel J z) (K : Finset I) : (K,z) ∈ records I D := by
  refine mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun i =>
    Fintype.mem_piFinset.mpr fun d => mem_box.mpr ((hz i d).trans ?_)⟩
  rw [Nat.cast_pow,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

def Recorded (X : I → J → ℤ) (T S : Finset I) (b : ℝ) (q : ℕ) (D : Type)
    [Fintype D] [DecidableEq D] (A : Sample I) : Prop :=
  ∃ k ∈ records I D, Labeled X T k.1 S b q k.2 A

omit [NeZero q] in
theorem recorded_uses : Uses (Recorded X T S b q D) T := by
  rintro A B hh ⟨k,hk,he⟩
  exact ⟨k,hk,labeled_uses _ _ hh he⟩

theorem recorded_of (hn : Fintype.card J ≤ Fintype.card I) (hx : SmallTags X)
    (hr : Represents X v) (ht : Tested v S b) (h : Equations v 0 B) (T : Finset I) :
    Recorded X T S b q D B := by
  obtain ⟨K,z,hz,he⟩ := make_labels hx hr ht h T
  exact ⟨_,mem_records hn hz K,he⟩

theorem recorded_step {P : Sample I → Prop} {H : Finset I} (hp : Uses P H)
    (hH : Disjoint H (T ∪ S)) (hb : b ∈ Set.Icc (0:ℝ) 1) (hT : Disjoint T S)
    (X : I → J → ℤ) (q : ℕ) [NeZero q] (D : Type) [Fintype D] [DecidableEq D] :
    prob (fun A => P A ∧ Recorded X T S b q D A) ≤
      recordCost (Fintype.card I) (Fintype.card D) * (prob P * b^(#T - Fintype.card J)) := by
  rw [← records_card]
  refine le_trans (prob_mono ?_) (prob_union_le (records I D)
    (fun k A => P A ∧ Labeled X T k.1 S b q k.2 A) _ ?_)
  · rintro A ⟨ha,k,hk,he⟩
    exact ⟨k,hk,ha,he⟩
  · rintro ⟨K,z⟩ _
    by_cases he : K ⊆ T ∧ #K ≤ Fintype.card J
    · refine (labeled_step hp hH hb.1 hT he.1 X z).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.1 hb.2 ?_) (prob_nonneg _))
      rw [card_sdiff_of_subset he.1]
      exact Nat.sub_le_sub_left he.2 _
    · rw [prob_of_empty (fun _ h => he ⟨h.2.1.1,h.2.1.2.1⟩)]
      exact mul_nonneg (prob_nonneg _) (pow_nonneg hb.1 _)

end Bernoulli.Spectrum
