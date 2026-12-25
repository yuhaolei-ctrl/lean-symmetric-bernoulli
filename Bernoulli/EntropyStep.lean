module

public import Bernoulli.PrefixChoice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The cost of revealing one more coordinate

Split by the size of the cost increment. The high-cost case can be
charged to that increment using just the alphabet bound.
-/

@[expose] public section

namespace Bernoulli.Parity

variable {n b k H m K : ℕ} {P : ℝ} {T J : Type} [Finite J] [Nonempty J]

theorem split_class (p : J → Prop) : ∃ S : Set J, S.Nonempty ∧
    (∀ i ∈ S, ∀ j ∈ S, p i ↔ p j) ∧ totalLog J ≤ sizeLog S + Real.log 2 := by
  classical
  let f := fun i => decide (p i)
  obtain ⟨S,hs,hc,hl⟩ := log_fiber f
  have ht := sizeLog_mono (Set.range_nonempty f) (Set.subset_univ _)
  have hh : sizeLog (Set.univ : Set Bool) = Real.log 2 := by
    simp [sizeLog]
  refine ⟨S,hs,?_,hl.trans (add_le_add le_rfl (ht.trans_eq hh))⟩
  intro i h j h'
  have he : (f i = true) ↔ (f j = true) := by rw [hc i h j h']
  simpa only [f,decide_eq_true_eq] using he

noncomputable def columnRatio (t H b : ℕ) : ℝ :=
  t * Real.log (2*(H:ℝ)+1) / Real.log b

theorem ratio_nonneg (t H b : ℕ) : 0 ≤ columnRatio t H b :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
    (by
      rcases b.eq_zero_or_pos with he|he
      · simp [he]
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ b from he)))

variable [Fintype T] {x : J → T → Fin n → ℤ}

theorem entropy_step (h : Parameters n b H m k K)
    (hx : ∀ i t a, |x i t a| ≤ (H:ℤ)) (hp : ∀ i, preCost b n (x i) ≤ P)
    (j : Fin n) (he : ∀ i a, truncRows j.val (x i) = truncRows j.val (x a)) :
    ∃ S : Set J, S.Nonempty ∧ (∀ i ∈ S, ∀ a ∈ S,
      truncRows (j.val+1) (x i) = truncRows (j.val+1) (x a)) ∧
      ∀ i ∈ S, totalLog J ≤ sizeLog S + (Real.log 2 + columnBudget n b m k K P) +
        columnRatio (Fintype.card T) H b * (preCost b (j.val+1) (x i) - preCost b j.val (x i)) := by
  classical
  obtain ⟨A,⟨a,ha⟩,hc,hl⟩ := split_class (fun i => Cheap b j (x i))
  have : Nonempty A := ⟨⟨a,ha⟩⟩
  let z := fun i : A => colAt (x i) j
  obtain ⟨S,hs,hh,hz⟩ := log_fiber z
  have hs' : sizeLog (Subtype.val '' S : Set J) = sizeLog S := by
    rw [sizeLog,Set.ncard_image_of_injective S Subtype.val_injective,sizeLog]
  refine ⟨Subtype.val '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨l,hl',rfl⟩
    have het : colAt (x i) j = colAt (x l) j := hh i hi l hl'
    funext t
    rw [prefix_next,prefix_next,he i l,het]
  rintro _ ⟨i,hi,rfl⟩
  change sizeLog A ≤ _ at hz
  rw [hs']
  by_cases hh' : Cheap b j (x i)
  · have hu : sizeLog (Set.range z) ≤ columnBudget n b m k K P :=
      cheap_choices (x := x ∘ Subtype.val) h (fun t => hx t.val) (fun t => hp t.val) j
        (fun s t => he s.val t.val) (fun t => (hc _ i.property _ t.property).mp hh')
    have hn := mul_nonneg (ratio_nonneg (Fintype.card T) H b)
      (sub_nonneg.mpr (preCost_next h.positive (x i) j))
    linarith only [hl,hz,hu,hn]
  have hb : 0 < Real.log b := lt_of_lt_of_le zero_lt_one h.log_le
  have hu := basic_choices z (H := H) (fun t l => hx t.val l j)
  have hh0 := column_budget_nonneg b m k K n
    ((charge_nonneg h.positive _).trans (hp a))
  have hn := mul_le_mul_of_nonneg_left (le_of_not_gt hh') (ratio_nonneg (Fintype.card T) H b)
  rw [columnRatio,div_mul_cancel₀ _ hb.ne'] at hn
  unfold columnRatio
  linarith only [hl,hz,hu,hh0,hn]

end Bernoulli.Parity
