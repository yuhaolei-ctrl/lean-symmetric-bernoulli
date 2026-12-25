module

public import Bernoulli.RuleBudget

/-!
# Revealing a matrix of small integers one column at a time

The number of coordinates is fixed. Until a coordinate is revealed
it is set to zero in every row.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {n b k : ℕ} {T : Type}

def truncRows (k : ℕ) (x : T → Fin n → ℤ) : T → Fin n → ℤ :=
  fun t i => if i.val < k then x t i else 0

def colAt (x : T → Fin n → ℤ) (j : Fin n) : T → ℤ := fun t => x t j

def preGrid (k : ℕ) (x : T → Fin n → ℤ) : Grid (Fin n) :=
  span ℤ (Set.range (truncRows k x))

noncomputable def preCost (b k : ℕ) (x : T → Fin n → ℤ) : ℝ :=
  charge b (minimum (preGrid k x) b)

theorem prefix_last (x : T → Fin n → ℤ) : truncRows n x = x := by
  funext t i
  exact ite_eq_left i.isLt

theorem prefix_first (x : T → Fin n → ℤ) : truncRows 0 x = 0 := by
  funext t i
  exact ite_eq_right (Nat.not_lt_zero _)

theorem prefix_next (x : T → Fin n → ℤ) (j : Fin n) (t : T) :
    truncRows (j.val+1) x t = truncRows j.val x t + colAt x j t • axis j := by
  funext i
  by_cases h : i = j
  · subst i
    simp [truncRows,colAt]
  have ht : i.val ≠ j.val := fun he => h (Fin.ext he)
  simp only [truncRows,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_of_ne h,smul_zero,add_zero]
  split <;> split <;> first | rfl | omega

theorem prefix_plane (x : T → Fin n → ℤ) (j : Fin n) (t : T) :
    truncRows j.val x t ∈ plane j := by
  change truncRows j.val x t j = 0
  simp [truncRows]

theorem pre_shadow {x : T → Fin n → ℤ} {j : Fin n} {V : Grid (Fin n)}
    (h : preGrid (j.val+1) x ≤ V) : preGrid j.val x ≤ shadow V j := by
  apply span_le.mpr
  rintro _ ⟨t,rfl⟩
  have ht : truncRows (j.val+1) x t ∈ V := h (subset_span ⟨t,rfl⟩)
  refine ⟨mem_grow.mpr ⟨_,ht,-colAt x j t,?_⟩,prefix_plane _ _ _⟩
  rw [prefix_next,neg_smul,add_neg_cancel_right]

theorem preCost_next (hb : 0 < b) (x : T → Fin n → ℤ) (j : Fin n) :
    preCost b j.val x ≤ preCost b (j.val+1) x := by
  have hs := minimum_spec (preGrid (j.val+1) x) hb
  exact ((minimum_spec _ hb).le_charge hb (pre_shadow hs.1)).trans (shadow_cost hs.2.1 hb j)

theorem preCost_mono (hb : 0 < b) (x : T → Fin n → ℤ) {k l : ℕ} (h : k ≤ l) (hl : l ≤ n) :
    preCost b k x ≤ preCost b l x := by
  induction l,h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    exact (ih (by omega)).trans (preCost_next hb x ⟨l,hl⟩)

theorem preCost_last (hb : 0 < b) {x : T → Fin n → ℤ} {L : Grid (Fin n)}
    (h : ∀ t, x t ∈ L) : preCost b n x ≤ charge b L := by
  apply (minimum_spec (preGrid n x) hb).le_charge hb
  rw [preGrid,prefix_last]
  exact span_le.mpr (Set.range_subset_iff.mpr h)

theorem preCost_eq {x y : T → Fin n → ℤ} (h : truncRows k x = truncRows k y) (b : ℕ) :
    preCost b k x = preCost b k y := by
  unfold preCost preGrid
  rw [h]

end Bernoulli.Parity
