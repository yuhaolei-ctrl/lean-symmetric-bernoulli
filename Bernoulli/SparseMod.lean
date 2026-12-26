module

public import Bernoulli.SparseLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding sparse solutions over arbitrary cyclic rings
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

theorem sparse_prob (q : ℕ) (hn : q ≠ 0) (T : Matrix I I (ZMod q)) (z : I → ZMod q) :
    prob (Sparse T z) ≤ (q:ℝ) * (3/5)^Fintype.card I := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases eq_or_ne q 1 with h|h
    · subst q
      rw [prob_of_empty (P := Sparse T z) (by rintro _ ⟨v,hv,_⟩; exact hv (Subsingleton.elim _ _))]
      positivity
    obtain ⟨p,hp,d,h⟩ := Nat.exists_prime_and_dvd h
    subst q
    have : Fact p.Prime := ⟨hp⟩
    have hd : 0 < d := Nat.pos_of_ne_zero fun he => hn (by rw [he,mul_zero])
    have : NeZero d := ⟨hd.ne'⟩
    have hlt : d < p*d := lt_mul_of_one_lt_left hd hp.one_lt
    obtain ⟨y,hy⟩ := lower_layer T z
    refine (prob_mono hy).trans ((prob_or_le _ _).trans ?_)
    have hl := affine_sparse_all (T.map (leftMod p d)) (leftMod p d ∘ z)
    refine (add_le_add ((prob_mono ?_).trans hl)
      (ih d hlt hd.ne' _ _)).trans ?_
    · rintro A ⟨v,hv,he,ha⟩
      exact ⟨v,he,active_pos hv,ha⟩
    rw [← one_add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega : 1+d ≤ p*d)

omit [DecidableEq I] in
theorem eligible_of_large (w : Range (Fintype.card I) l u m)
    {v : I → ℤ} (hb : ∀ i, |v i| ≤ ((2^m:ℕ):ℤ))
    {x : I → ZMod q} (he : ∀ i, (v i:ZMod q) = x i)
    (ha : Fintype.card I/128 < #(active x)) : Eligible u m v := by
  refine ⟨hb,fun S hs => ?_⟩
  have h : 128 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by have := w.window.small; omega : 7 ≤ u)
  have hl := hs.trans (Nat.div_le_div_left h (by decide))
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hl.trans_lt ha)
  refine ⟨i,hi',fun hv => mem_active.mp hi ?_⟩
  rw [← he,hv,Int.cast_zero]

end Bernoulli.Arc
