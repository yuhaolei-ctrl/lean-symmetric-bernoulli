module

public import Bernoulli.LabelCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplying the two block estimates
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D J : Type} [Fintype J] {X : I → J → ℤ} {v : I → D → ZMod q}
    {T K S : Finset I} {B A : Sample I} {b : ℝ}
variable [DecidableEq I] {z : I → D → ℤ}

variable {U L : Finset I} {c : ℝ} [Fintype D] [DecidableEq D]

theorem one_record (hb : b ∈ Set.Icc (0:ℝ) 1) (hT : Disjoint T S)
    (X : I → J → ℤ) (q : ℕ) [NeZero q] (D : Type) [Fintype D] [DecidableEq D] :
    prob (Recorded X T S b q D) ≤
      recordCost (Fintype.card I) (Fintype.card D) * b^(#T - Fintype.card J) := by
  have hp : Uses (fun _ : Sample I => True) ∅ := fun _ _ _ _ => trivial
  have h := recorded_step hp (disjoint_empty_left _) hb hT X q D
  have he : prob (fun _ : Sample I => True) = 1 := by simp [prob_eq_mean,mean_const]
  simpa only [he,one_mul,true_and] using h

def PairFit (X : I → J → ℤ) (U L : Finset I) (b c : ℝ) (q : ℕ) (D : Type)
    (A : Sample I) : Prop :=
  ∃ v : I → D → ZMod q, Represents X v ∧ Tested v U b ∧ Tested v L c ∧ Equations v 0 A

theorem record_pair (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hn : Fintype.card J ≤ Fintype.card I) (hx : SmallTags X) :
    prob (PairFit X U L b c q D) ≤
      recordCost (Fintype.card I) (Fintype.card D)^2 *
        (c^(#((U ∪ L)ᶜ) - Fintype.card J) * b^(#(L \ U) - Fintype.card J)) := by
  let H := (U ∪ L)ᶜ
  let T := L \ U
  have ht : Disjoint T U := sdiff_disjoint
  have hh : Disjoint H (T ∪ U) := disjoint_compl_left.mono_right
    (union_subset (sdiff_subset.trans subset_union_right) subset_union_left)
  have hl : Disjoint H L := disjoint_compl_left.mono_right subset_union_right
  have hu := recorded_step (P := Recorded X H L c q D) recorded_uses hh hb ht X q D
  have hr : 0 ≤ recordCost (Fintype.card I) (Fintype.card D) := by
    unfold recordCost
    positivity
  refine le_trans (prob_mono ?_) (hu.trans ?_)
  · rintro A ⟨v,hv,ha,ha',he⟩
    exact ⟨recorded_of hn hx hv ha' he H,recorded_of hn hx hv ha he T⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (one_record hc hl X q D) (pow_nonneg hb.1 _)) hr) ?_
    unfold H T
    apply le_of_eq
    ring

def Fits (S U L : Finset I) (b c z : ℝ) (d q : ℕ) [NeZero d] (D : Type)
    (A : Sample I) : Prop :=
  ∃ v : I → D → ZMod q, z ≤ chance d v S 0 ∧
    (∀ i ∉ S, chance d v S 0 ≤ 2 * chance d v S (v i)) ∧
    Tested v U b ∧ Tested v L c ∧ Equations v 0 A

theorem fits_bound {d : ℕ} [NeZero d] {z : ℝ} (hz : 0 ≤ z)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    (z/2)^Fintype.card I * prob (Fits S U L b c z d q D) ≤
      recordCost (Fintype.card I) (Fintype.card D)^2 *
        (c^(#((U ∪ L)ᶜ) - #S) * b^(#(L \ U) - #S)) := by
  refine weighted_swap (P := fun t : I → I → Coin d => PairFit (tags S t) U L b c q D) ?_ ?_
  · rintro A ⟨v,hv,hh,ht,hl,he⟩
    exact (represent_chance v hz hv hh).trans (prob_mono fun _ hr => ⟨v,hr,ht,hl,he⟩)
  · intro t
    simpa only [Fintype.card_coe] using record_pair (q := q) (D := D)
      (U := U) (L := L) hb hc (by rw [Fintype.card_coe]; exact card_le_univ S) (tags_small S t)

end Bernoulli.Spectrum
