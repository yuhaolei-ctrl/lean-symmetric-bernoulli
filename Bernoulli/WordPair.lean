module

public import Bernoulli.WordPacking
public import Bernoulli.SimpleBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear control for digit words
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] {B : Sample I}
  {X : J → I → ℤ} {S : Set J} {m k : ℕ} {v z : I → ℤ} {c : ℝ}

theorem Mixture.pair_one (hv : Mixture X S m v) (hc : 0 ≤ c)
    (hh : ∀ i ∈ S, ∀ j ∈ S, |dualPair B (X i - X j) z| ≤ c) :
    |dualPair B v z| ≤ m*c := by
  induction hv with
  | zero => simp [dualPair,realVec_zero]
  | diff hi hj => simpa using hh _ hi _ hj
  | add _ _ h1 h2 =>
    rw [dual_add,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | weaken _ hl ih => exact ih.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hc)

def PairBound (B : Sample I) (X : J → I → ℤ) (c : ℝ) : Prop :=
  ∀ i j k l, |dualPair B (X i-X j) (X k-X l)| ≤ c

theorem Mixture.pair (hv : Mixture X S m v) (hz : Mixture X S k z)
    (hc : 0 ≤ c) (hh : PairBound B X c) :
    |dualPair B v z| ≤ (m:ℝ) * k * c := by
  rw [mul_assoc]
  apply hv.pair_one (by positivity)
  intro i _ j _
  rw [dual_symm]
  exact hz.pair_one hc (fun k _ l _ => hh k l i j)

theorem cap_of_scaled {n u : ℕ} {t : ℤ}
    (h : |(t:ℝ)| * ((2:ℝ)^u)^110 ≤ n) : |t| ≤ (Bulk.cap n u:ℤ) := by
  have hh : t.natAbs ≤ Bulk.cap n u := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact h
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh

theorem word_pair_bound {n u : ℕ} {B : Sample (Fin n)} {X : J → Fin n → ℤ}
    {v z : Fin n → ℤ} {t : ℤ}
    (hv : Mixture X S (k+k) v) (hz : Mixture X S (k+k) z)
    (hc : 0 ≤ c) (hh : PairBound B X c)
    (hk : (2*(k:ℝ))^2 * c * ((2:ℝ)^u)^110 ≤ n)
    (ht : (t:ℝ) = dualPair B v z) : |t| ≤ (Bulk.cap n u:ℤ) := by
  apply cap_of_scaled
  rw [ht]
  refine (mul_le_mul_of_nonneg_right (hv.pair hz hc hh) (by positivity)).trans ?_
  rwa [Nat.cast_add,← two_mul,← sq]

end Bernoulli.Parity
