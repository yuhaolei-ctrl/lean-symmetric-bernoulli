module

public import Bernoulli.EntropyStep
import Mathlib.Tactic.Linarith

/-!
# Counting bounded row tuples contained in a lattice of small height

There is no need to specify the containing lattice to the decoder.
It may depend on the tuple. Sum the cost increments only along the
sequence of prefixes selected by the fiber argument.
-/

@[expose] public section

namespace Bernoulli.Parity

variable {n b k H m K : ℕ} {P : ℝ} {T J : Type} [Finite J] [Nonempty J]
  [Fintype T] {x : J → T → Fin n → ℤ}

noncomputable def encodingCost (n t b H m k K : ℕ) (P : ℝ) : ℝ :=
  n * (Real.log 2 + columnBudget n b m k K P) + columnRatio t H b * P

theorem suffix_count (h : Parameters n b H m k K)
    (hx : ∀ i t a, |x i t a| ≤ (H:ℤ)) (hp : ∀ i, preCost b n (x i) ≤ P)
    (hi : Function.Injective x) (r l : ℕ) (hn : l+r = n)
    (he : ∀ i a, truncRows l (x i) = truncRows l (x a)) (a : J) :
    totalLog J ≤ r * (Real.log 2 + columnBudget n b m k K P) +
      columnRatio (Fintype.card T) H b * (P-preCost b l (x a)) := by
  classical
  induction r generalizing J l with
  | zero =>
    rw [Nat.add_zero] at hn
    subst l
    have hs : Subsingleton J := ⟨fun i j => hi (by
      simpa only [prefix_last] using he i j)⟩
    rw [totalLog,Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩,Nat.cast_one,Real.log_one,
      Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg (ratio_nonneg _ _ _) (sub_nonneg.mpr (hp a))
  | succ r ih =>
    let j : Fin n := ⟨l,by omega⟩
    obtain ⟨S,⟨i,hi'⟩,hh,hl⟩ := entropy_step h hx hp j he
    have : Nonempty S := ⟨⟨i,hi'⟩⟩
    have ht := ih (J := S) (x := x ∘ Subtype.val) (fun t => hx t.val)
      (fun t => hp t.val) (hi.comp Subtype.val_injective) (l+1) (by omega)
      (fun u v => hh u u.property v v.property) ⟨i,hi'⟩
    have hg := hl i hi'
    change sizeLog S ≤ r * (Real.log 2 + columnBudget n b m k K P) +
      columnRatio (Fintype.card T) H b * (P-preCost b (l+1) (x i)) at ht
    dsimp only [j] at hg
    rw [preCost_eq (he i a) b] at hg
    rw [Nat.cast_succ]
    linarith only [ht,hg]

theorem encode (h : Parameters n b H m k K)
    (hx : ∀ i t a, |x i t a| ≤ (H:ℤ)) (hi : Function.Injective x)
    (hp : ∀ i, ∃ L : Grid (Fin n), (∀ t, x i t ∈ L) ∧ charge b L ≤ P) :
    totalLog J ≤ encodingCost n (Fintype.card T) b H m k K P := by
  have hh (i : J) : preCost b n (x i) ≤ P := by
    obtain ⟨L,hL,ht⟩ := hp i
    exact (preCost_last h.positive hL).trans ht
  obtain ⟨a⟩ := (inferInstance : Nonempty J)
  refine (suffix_count h hx hh hi n 0 (zero_add n)
    (fun i j => by rw [prefix_first,prefix_first]) a).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (charge_nonneg h.positive _)) (ratio_nonneg _ _ _))

end Bernoulli.Parity
