module

public import Bernoulli.Mixture
import Mathlib.Tactic.Positivity

/-!
# Packing by controlled sums from a spread residue set
-/

@[expose] public section

namespace Bernoulli.Parity

open Module
open scoped Pointwise

variable {I J : Type} [Fintype I] {x : J → I → ℤ} {S : Set J} {b : ℕ}

def wordLength (b m : ℕ) := 2^m * 2^(20*b)

theorem word_pack (a : S) (h : Spread (residues x a) ((1/2:ℝ)^b) 1) (m : ℕ) :
    ∃ (U : Type), Finite U ∧ Nonempty U ∧ ∃ v : U → lattice x S,
      Function.Injective v ∧ (∀ t, Mixture x S (wordLength b m) (v t).val) ∧
      m * digitLog (finrank ℤ (lattice x S)) b ≤ totalLog U := by
  classical
  have : Nonempty S := ⟨a⟩
  have ha : (residues x a).Nonempty := Set.range_nonempty _
  let A := sums (residues x a) (20*b)
  have : Nonempty A := (sums_nonempty ha _).to_subtype
  have ht := fill ha b h
  rw [binary_total,residue_dim] at ht
  change digitLog (finrank ℤ (lattice x S)) b ≤ sizeLog A at ht
  choose d hd hw using fun y : A => mixture_digit (x := x) a (20*b) y.val y.property
  obtain ⟨v,hi,hv⟩ := mixture_words d hd hw m
  refine ⟨Fin m → A,inferInstance,inferInstance,v,hi,?_,?_⟩
  · exact fun t => (hv t).weaken (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [totalLog,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

end Bernoulli.Parity
