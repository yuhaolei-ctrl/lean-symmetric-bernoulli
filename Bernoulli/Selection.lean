module

public import Bernoulli.Walk
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two disjoint coordinate sets with small remaining alphabets

Choose a set of coordinates of maximal size among those on which the
collision probability drops at a prescribed rate. If the full distribution
has sufficiently large collision probability, every unused entry is an
almost period. A second set is chosen from the remaining coordinates.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {G Ω ι : Type} [AddCommGroup G] [Fintype Ω]

/-- One step of the greedy procedure. -/
noncomputable def rate : ℝ := 1 - 1/67108864

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem rate_lt_one : rate < 1 := by norm_num [rate]

/-- A shift with large correlation. -/
def Near (f : Ω → G) (t : G) : Prop :=
  collision f - corr f t ≤ collision f / 33554432

theorem near_zero (f : Ω → G) : Near f 0 := by
  rw [Near,corr_zero,sub_self]
  exact div_nonneg (collision_nonneg _) (by norm_num)

/-- Possible coefficient values in a prescribed finite alphabet. -/
noncomputable def alphabet (A : Finset G) (f : Ω → G) : Finset G := by
  classical
  exact A.filter (Near f)

@[simp] theorem mem_alphabet {A : Finset G} {f : Ω → G} {t : G} :
    t ∈ alphabet A f ↔ t ∈ A ∧ Near f t := by
  classical
  exact mem_filter

theorem alphabet_bound [IsAddTorsionFree G] [Nonempty Ω] (f : Ω → G) (A : Finset G)
    (h : 2 ≤ #(alphabet A f)) : (#(alphabet A f) : ℝ) * collision f ≤ 1/1024 := by
  have he := corr_alphabet f h (d := collision f / 33554432)
    (fun _ ht => (mem_alphabet.mp ht).2) 12 (by norm_num; linarith)
  norm_num at he ⊢
  exact he

variable [Fintype ι] [DecidableEq ι]

theorem walk_decreases (v : ι → G) {i : ι} {I : Finset ι} (hi : i ∉ I) :
    collision (walk v (insert i I)) ≤ collision (walk v I) := by
  rw [collision_insert v hi]
  have h := agree_le (walk v I) (fun x => walk v I x + v i)
  rw [collision_shift,max_self] at h
  change corr (walk v I) (v i) ≤ _ at h
  linarith

theorem walk_antitone (v : ι → G) {I J : Finset ι} (h : I ⊆ J) :
    collision (walk v J) ≤ collision (walk v I) := by
  have h' (S : Finset ι) : collision (walk v (S ∪ I)) ≤ collision (walk v I) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [insert_union]
      by_cases he : a ∈ S ∪ I
      · rw [insert_eq_of_mem he]
        exact ih
      · exact (walk_decreases v he).trans ih
  simpa only [union_eq_left.mpr h] using h' J

theorem walk_drop (v : ι → G) {i : ι} {I : Finset ι} (hi : i ∉ I)
    (h : ¬ Near (walk v I) (v i)) :
    collision (walk v (insert i I)) ≤ collision (walk v I) * rate := by
  rw [collision_insert v hi,rate]
  unfold Near at h
  linarith

/-- All entries outside a small set of coordinates are near periods,
except for indices excluded from the choice in advance. -/
theorem select_one (v : ι → G) (U : Finset ι) {k : ℕ}
    (h : rate^k < collision (walk v univ)) :
    ∃ I ⊆ U, #I < k ∧ ∀ j ∈ U, j ∉ I → Near (walk v I) (v j) := by
  classical
  let S := U.powerset.filter fun I => collision (walk v I) ≤ rate^#I
  have he : (∅ : Finset ι) ∈ S := by
    apply mem_filter.mpr
    rw [card_empty,pow_zero]
    exact ⟨mem_powerset.mpr (empty_subset _),collision_le_one _⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image S card ⟨∅,he⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hI
  have hsub := mem_powerset.mp hs
  refine ⟨I,hsub,?_,?_⟩
  · by_contra! hge
    have ht := (walk_antitone v (subset_univ I)).trans hc
    exact (not_le_of_gt h) (ht.trans (pow_le_pow_of_le_one rate_pos.le rate_lt_one.le hge))
  · intro j hj hj'
    by_contra hn
    have hmem : insert j I ∈ S := by
      apply mem_filter.mpr
      rw [card_insert_of_notMem hj',pow_succ]
      exact ⟨mem_powerset.mpr (insert_subset hj hsub),
        (walk_drop v hj' hn).trans (mul_le_mul_of_nonneg_right hc rate_pos.le)⟩
    have := hmax _ hmem
    rw [card_insert_of_notMem hj'] at this
    omega

/-- Two disjoint small sets of indices controlling all remaining entries. -/
theorem select_two (v : ι → G) {k : ℕ} (h : rate^k < collision (walk v univ)) :
    ∃ I J : Finset ι, #I < k ∧ #J < k ∧ Disjoint I J ∧
      ∀ j ∉ I ∪ J, Near (walk v I) (v j) ∧ Near (walk v J) (v j) := by
  obtain ⟨I,_,hi,hI⟩ := select_one v univ h
  obtain ⟨J,hsub,hj,hJ⟩ := select_one v (Iᶜ) h
  refine ⟨I,J,hi,hj,disjoint_left.mpr (fun _ hx hy => mem_compl.mp (hsub hy) hx),?_⟩
  intro j he
  simp only [mem_union,not_or] at he
  exact ⟨hI j (mem_univ j) he.1,hJ j (mem_compl.mpr he.1) he.2⟩

end Bernoulli
