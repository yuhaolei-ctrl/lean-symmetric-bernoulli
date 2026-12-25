module

public import Bernoulli.WordSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering a factor of log n in the index estimate

Use the same cyclic labels on an entire block of digit words. If the
label set is too small, one class yields an isotropic lattice of nearly
the full rank. Encoding uses the original bounded generators.
-/

@[expose] public section

namespace Bernoulli

open Module Matrix Parity Bulk

variable {n l u : ℕ} {J : Type} [Finite J] [Nonempty J]
  {B : Sample (Fin n)} (w : Window n l u)

def GridFailure (l u : ℕ) {n : ℕ} (B : Sample (Fin n)) : Prop :=
  LowIsotropic (firstPrice u) (secondPrice u) 2 (priceDigits u) (l/16) (ruleRadius l u) u B

def BranchFailure (l u : ℕ) {n : ℕ} (B : Sample (Fin n)) : Prop :=
  AmplifiedFailure l u B ∨ GridFailure l u B

include w

theorem branch_failure_bound :
    prob (BranchFailure (n := n) l u) ≤ (1+((n:ℝ)+1)^2) * (1/2:ℝ)^(n*u) := by
  rw [add_mul,one_mul]
  exact (prob_or_le _ _).trans (add_le_add (amplified_tail w)
    (isotropic_tail (Nat.two_pow_pos _) w.first_pos w.parameters w.digits_cost u))

theorem index_gain {X : J → Fin n → ℤ}
    (hB : ¬BitSingular B) (hg : ¬GridFailure l u B) (v : Fin n → ℤ)
    (hi : Function.Injective X) (hx : ∀ j i, |X j i| ≤ ((1:ℕ):ℤ))
    (hs : ∀ j, Whole (dualPair B (X j) (X j)))
    (hp : PairBound B X (allowance n l u)) (hz : (n:ℝ) ≤ totalLog J * 2^u) :
    (l:ℝ) * totalLog J < 800000000000000000 * logIndex B v := by
  obtain ⟨S,a,he,hr,hj,hh⟩ := word_source w hi hx hz
  let L := lattice X S
  obtain ⟨t,ht,hc,ho,hw⟩ := w.record (lattice_generated hx S) hr hh
  obtain ⟨V,hV,hq,hf⟩ := word_zero hB v (clear_lattice hB v hs S)
    (by simpa only [Nat.cast_one] using hx) (by unfold allowance; positivity) hp
    (allowance_bound n l u) a he
  have hk : (depth l:ℝ) * finrank ℤ L < 1000000000000000 * logIndex B v := by
    by_contra! hn
    have hd := w.rank_deficit hr (Submodule.finrank_mono hV) ht hn hf
    exact hg ⟨hB,L,t,⟨V,hV,hq,hd⟩,hc,ho,hw⟩
  have hl : (l:ℝ) ≤ 200 * depth l := by exact_mod_cast w.depth_large.2
  have h1 := mul_le_mul hl hj (totalLog_nonneg J) (by positivity)
  unfold L at hk
  linarith only [hk,h1]

theorem branch_gain (hg : ¬BranchFailure l u B) (v : Fin n → ℤ)
    (x : J → Fin n → Bool) (hi : Function.Injective x) (hx : ∀ i, Branch B (x i))
    (hr : 2 * (n:ℝ) ≤ totalLog J * 2^u) :
    (l:ℝ) * totalLog J < 1600000000000000000 * logIndex B v := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have hB := (hx j).1
  obtain ⟨S,hs,hl,hS,hp⟩ := amplified_cluster w (x := x) hB
    (fun h => hg (.inl h)) (fun i => (hx i).2.1) hr
  have : Nonempty S := hs.to_subtype
  let X := fun i : S => intCol (x i.val)
  have h1 : Function.Injective X := intCol_inj.comp (hi.comp Subtype.val_injective)
  have h2 (i : S) (t : Fin n) : |X i t| ≤ ((1:ℕ):ℤ) := by
    unfold X
    cases h : x i.val t <;> simp [intCol,h]
  have h3 (i : S) : Whole (dualPair B (X i) (X i)) := by
    unfold X
    rw [dual_self]
    exact (hx i.val).2.2
  have hh := index_gain (J := S) (X := X) w hB (fun h => hg (.inr h)) v h1 h2 h3 hp hS
  change (l:ℝ) * sizeLog S < _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) l)]

end Bernoulli
