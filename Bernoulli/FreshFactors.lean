module

public import Bernoulli.DivisorMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset products of new primes force many divisors
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

variable {x : I → Bool} {b : Bool}

variable {a r' L s g : ℕ}

def newFactors (L a b : ℕ) := b.primeFactors.filter fun p => p ≤ 2^L ∧ ¬ p ∣ a

theorem subsets_divide {a b : ℕ} (hL : 2^(L*s) ≤ M)
    (h : s ≤ #(newFactors L a b)) : 2^s ≤ #(recent M a b) := by
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq h
  rw [← hs,← card_powerset]
  have hh {T : Finset ℕ} (ht : T ∈ S.powerset) {p : ℕ} (hp : p ∈ T) :
      p ∈ b.primeFactors ∧ p ≤ 2^L ∧ ¬ p ∣ a :=
    mem_filter.mp (hS (mem_powerset.mp ht hp))
  have prime {T : Finset ℕ} (ht : T ∈ S.powerset) :
      ∀ p ∈ T, Nat.Prime p := fun _ hp => (Nat.mem_primeFactors.mp (hh ht hp).1).1
  apply card_le_card_of_injOn (fun T => ∏ p ∈ T, p)
  · intro T ht
    have hu := (mem_powerset.mp ht)
    have hm := (card_le_card hu).trans_eq hs
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
    · exact prod_pos fun p hp => (prime ht p hp).pos
    · refine (prod_le_pow_card T id (2^L) (fun _ hp => (hh ht hp).2.1)).trans ?_
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hm)).trans hL
    · exact Nat.Coprime.prod_left fun p hp =>
        (prime ht p hp).coprime_iff_not_dvd.mpr (hh ht hp).2.2
    · exact (prod_dvd_prod_of_subset T _ id (fun _ hp =>
        (hh ht hp).1)).trans b.prod_primeFactors_dvd
  intro T ht U hu he
  exact (Nat.primeFactors_prod (prime ht)).symm.trans
    ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (prime hu)))

theorem multiple_slots (n u i r : ℕ) :
    2^(r*u) * slots n u (i+r) ≤ slots n u i := by
  rw [slots,slots,add_mul,pow_add,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

def factorBits (u : ℕ) := 2^(8*u)

theorem small_new {a b : ℕ} (h : #(recent (cutoff n u) a b) < limit n u) :
    #(newFactors (factorBits u) a b) < slots n u 30 := by
  refine lt_of_not_ge (fun hu => h.not_ge (subsets_divide ?_ hu))
  exact Nat.pow_le_pow_right (by decide)
    ((multiple_slots n u 22 8).trans (slots_anti (by decide)))

end Bernoulli.Frame
