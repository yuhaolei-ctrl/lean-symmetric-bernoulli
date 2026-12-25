module

public import Bernoulli.BinaryWords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A large bounded subset of the difference lattice

Choose one subset once. For every word length m there is a packing
inside its lattice of logarithmic size at least m times the available
entropy of the digits.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module

variable {I J : Type} [Fintype I] {K b : ℕ}

noncomputable def digitLog (r b : ℕ) : ℝ :=
  (1-(1/2:ℝ)^b) * (r * Real.log 2) - 2^(20*b)

def radius (K b m : ℕ) : ℕ := 2^m * (2^(20*b) * (2*K))

def Packed (L : Grid I) (K b : ℕ) : Prop :=
  ∀ m : ℕ, ∃ (U : Type), Finite U ∧ Nonempty U ∧ ∃ v : U → L,
    Function.Injective v ∧ (∀ u i, |(v u).val i| ≤ (radius K b m:ℤ)) ∧
    (m:ℝ) * digitLog (finrank ℤ L) b ≤ totalLog U

theorem pack_residues {x : J → I → ℤ} (hx : ∀ j i, |x j i| ≤ (K:ℤ)) {S : Set J} (a : S)
    (h : Spread (residues x a) ((1/2:ℝ)^b) 1) : Packed (lattice x S) K b := by
  classical
  have : Nonempty S := ⟨a⟩
  have ha : (residues x a).Nonempty := Set.range_nonempty _
  let A := sums (residues x a) (20*b)
  have : Nonempty A := (sums_nonempty ha _).to_subtype
  have ht := fill ha b h
  rw [binary_total,residue_dim] at ht
  change digitLog (finrank ℤ (lattice x S)) b ≤ sizeLog A at ht
  have hb (y : A) := short_digit hx a (20*b) y y.property
  choose d hd hw using hb
  intro m
  obtain ⟨v,hi,hv⟩ := digit_words d hd hw m
  refine ⟨Fin m → A,inferInstance,inferInstance,v,hi,?_,?_⟩
  · intro u i
    refine (hv u i).trans ?_
    rw [radius,Nat.cast_mul (2^m),Nat.cast_pow 2 m,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right
    · omega
    · exact Nat.cast_nonneg _
  · rw [totalLog,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

theorem packed_slice [Finite J] [Nonempty J] (x : J → I → ℤ)
    (hx : ∀ j i, |x j i| ≤ (K:ℤ)) (b : ℕ) :
    ∃ S : Set J, S.Nonempty ∧
      totalLog J ≤ sizeLog S + (1/2:ℝ)^b * budget (Fintype.card I) (stride I K) ∧
      Packed (lattice x S) K b := by
  have hr : (1/2:ℝ)^b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨S,a,he,hs⟩ := grid_slice x hx hr
  exact ⟨S,⟨_,a.property⟩,he,pack_residues hx a hs⟩

end Bernoulli.Parity
