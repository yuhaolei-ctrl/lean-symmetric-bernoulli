module

public import Bernoulli.FreshFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic budget for all prime divisors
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

def largeFactors (L b : ℕ) := b.primeFactors.filter fun p => 2^L < p

theorem packing_factors {b : ℕ} (hb : 0 < b) {S : Finset ℕ} (hs : S ⊆ b.primeFactors)
    (hp : ∀ p ∈ S, 2^L ≤ p) : 2^(L*#S) ≤ b := by
  rw [pow_mul,← prod_const]
  exact (prod_le_prod hp).trans (Nat.le_of_dvd hb
    ((prod_dvd_prod_of_subset S _ id hs).trans b.prod_primeFactors_dvd))

theorem count_factors {b : ℕ} (hb : 0 < b) (h : b ≤ 2^s) : #b.primeFactors ≤ s := by
  have he := packing_factors (L := 1) hb Subset.rfl
    (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)
  rw [one_mul] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans h)

theorem count_large {b : ℕ} (hb : 0 < b) (hd : b ≤ 2^(n*2^(2*u))) :
    #(largeFactors (factorBits u) b) ≤ slots n u 6 := by
  have he := packing_factors (L := factorBits u) hb (filter_subset
    (fun p => 2^(factorBits u) < p) b.primeFactors) (fun _ h => (mem_filter.mp h).2.le)
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans hd)
  rw [slots,Nat.le_div_iff_mul_le (by positivity)]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*u))
  rw [mul_assoc,← pow_add,show 6*u+2*u=8*u by omega,mul_comm]
  exact hi

theorem split_factors {a b g : ℕ} (hl : 0 < b) (hb : b ≤ 2^(n*2^(2*u)))
    (hg : 0 < g) (h : g ≤ limit n u) (hc : ∀ p, p.Prime → p ∣ a → p ∣ b → p ∣ g)
    (ht : #(recent (cutoff n u) a b) < limit n u) :
    #b.primeFactors ≤ 3 * slots n u 6 := by
  have hs : b.primeFactors ⊆ g.primeFactors ∪ newFactors (factorBits u) a b ∪
      largeFactors (factorBits u) b := by
    intro p hp
    obtain ⟨hn,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases lt_or_ge (2^(factorBits u)) p with he|he
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
    apply mem_union_left
    by_cases ha : p ∣ a
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hn,hc p hn ha hd,hg.ne'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,he,ha⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 := count_large hl hb
  have h2 := small_new ht
  have h3 := count_factors hg h
  have h4 := slots_anti (n := n) (u := u) (by decide : 6 ≤ 30)
  omega

end Bernoulli.Frame
