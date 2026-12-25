module

public import Bernoulli.Match
public import Bernoulli.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting equal or opposite rows

The two orientations of an ordered pair encode the two possible signs. This
gives exactly `n(n−1)` events, each of probability `2⁻ⁿ`. Opposite orientations
are disjoint. All other distinct events have intersection probability
`2^(1−2n)`.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι : Type} {i j k l : ι} {b c : Bool}

theorem prob_match [Finite ι] (hij : i ≠ j) (b : Bool) :
    prob (Match i j b) = (1/2 : ℝ) ^ Nat.card ι := by
  rw [prob, match_card hij b, card_split i, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : 0 < (Nat.card (Sample (Rest i)) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [div_pow, one_pow]
  field_simp

theorem prob_two_match [Finite ι] (hij : i ≠ j) (hkl : k ≠ l) (hk : k ≠ i) (hl : l ≠ i)
    (b c : Bool) :
    prob (fun A => Match i j b A ∧ Match k l c A) = 2 * ((1/2 : ℝ) ^ Nat.card ι)^2 := by
  let k' : Rest i := ⟨k,hk⟩
  rw [prob, two_match_card hij hkl hk hl b c, card_split i, card_split k', card_rest]
  have hn : 0 < (Nat.card (Sample (Rest k')) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have : Nonempty ι := ⟨i⟩
  have hpos : 0 < Nat.card ι := Nat.card_pos
  have e : (2 : ℝ) ^ Nat.card ι = 2 ^ (Nat.card ι - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  push_cast
  rw [div_pow, one_pow, e]
  change (Nat.card (Sample (Rest k')) : ℝ) /
    (Nat.card (Sample (Rest k')) * 2 ^ (Nat.card ι - 1) * (2 ^ (Nat.card ι - 1) * 2)) = _
  field_simp

variable [LinearOrder ι]

/-- For each unordered pair, use one orientation for equality, the other for opposition. -/
def oriented (a : ι × ι) : Sample ι → Prop := Match a.1 a.2 (decide (a.2 < a.1))

theorem repeated_iff_oriented [Fintype ι] (A : Sample ι) :
    Repeated A ↔ ∃ a ∈ (univ : Finset ι).offDiag, oriented a A := by
  rw [repeated_iff_match]
  constructor
  · rintro ⟨i,j,hij,b,h⟩
    by_cases he : decide (j < i) = b
    · exact ⟨(i,j), by simp [hij], by simpa [oriented, he] using h⟩
    · refine ⟨(j,i), by simp [hij.symm], ?_⟩
      have hb : decide (i < j) = b := by
        rcases lt_or_gt_of_ne hij with e | e <;>
          cases b <;> simp_all [not_lt.mpr e.le]
      simpa [oriented,hb] using h.swap
  · rintro ⟨⟨i,j⟩,hij,h⟩
    exact ⟨i,j,(mem_offDiag.mp hij).2.2,_,h⟩

theorem prob_oriented_swap [Finite ι] (hij : i ≠ j) :
    prob (fun A => oriented (i,j) A ∧ oriented (j,i) A) = 0 := by
  apply prob_of_empty
  rintro A ⟨h,g⟩
  have e : decide (j < i) = decide (i < j) := Match.unique h (Match.swap g)
  rcases lt_or_gt_of_ne hij with u | u <;> simp [u, not_lt.mpr u.le] at e

theorem oriented_inter_le [Finite ι] (hij : i ≠ j) (hkl : k ≠ l) (hd : (i,j) ≠ (k,l)) :
    prob (fun A => oriented (i,j) A ∧ oriented (k,l) A) ≤ 2 * ((1/2 : ℝ) ^ Nat.card ι)^2 := by
  by_cases h : k ≠ i ∧ l ≠ i
  · exact (prob_two_match hij hkl h.1 h.2 _ _).le
  by_cases g : k ≠ j ∧ l ≠ j
  · have eq : prob (fun A => oriented (i,j) A ∧ oriented (k,l) A) =
        prob (fun A => Match j i (decide (j < i)) A ∧ oriented (k,l) A) := by
      apply prob_congr
      intro A
      exact and_congr ⟨Match.swap, Match.swap⟩ Iff.rfl
    rw [eq]
    exact (prob_two_match hij.symm hkl g.1 g.2 _ _).le
  have e : k = j ∧ l = i := by
    by_cases ki : k = i
    · subst k
      have lj : l = j := by by_contra hl; exact g ⟨hij,hl⟩
      subst l
      exact (hd rfl).elim
    · have li : l = i := by by_contra hl; exact h ⟨ki,hl⟩
      subst l
      exact ⟨by by_contra kj; exact g ⟨kj,hij⟩,rfl⟩
  rw [e.1,e.2,prob_oriented_swap hij]
  positivity

theorem repeated_bounds (n : ℕ) :
    let m := n*n-n
    (m : ℝ) * (1/2 : ℝ)^n - (m.choose 2 : ℝ) * (2 * ((1/2 : ℝ)^n)^2) ≤ d n ∧
    d n ≤ (m : ℝ) * (1/2 : ℝ)^n := by
  let s := (univ : Finset (Fin n)).offDiag
  have hc : #s = n*n-n := by simp [s, offDiag_card]
  have he : d n = prob (fun A => ∃ a ∈ s, oriented a A) :=
    prob_congr repeated_iff_oriented
  have hp : ∀ a ∈ s, prob (oriented a) = (1/2 : ℝ)^n := by
    intro a ha
    rw [oriented, prob_match (mem_offDiag.mp ha).2.2]
    simp
  have hm : ∑ a ∈ s, prob (oriented a) = ((n*n-n : ℕ) : ℝ) * (1/2 : ℝ)^n := by
    rw [sum_congr rfl hp, sum_const, nsmul_eq_mul, hc]
  dsimp only
  rw [he, ← hm]
  refine ⟨sub_le_iff_le_add.mpr ?_, prob_union_le_sum s oriented⟩
  rw [← hc]
  apply bonferroni
  intro a ha b hb hab
  simpa using oriented_inter_le (mem_offDiag.mp ha).2.2 (mem_offDiag.mp hb).2.2 hab

theorem prob_decomposition (n : ℕ) : p n = d n + r n := by
  rw [p, prob_split _ Repeated, d, r]
  congr 1
  exact prob_congr fun _ => and_iff_right_of_imp Repeated.singular

end Bernoulli
