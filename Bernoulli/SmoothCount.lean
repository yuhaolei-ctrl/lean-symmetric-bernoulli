module

public import Bernoulli.SquareSieve
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A small set of integers composed of the first few primes

Repeatedly encode the odd parts of the prime exponents, and retain
the final iterated square root. The integer can be as large as a
factorial in the dimension.
-/

@[expose] public section

namespace Bernoulli

open Finset

theorem smooth_step (N k : ℕ) :
    #(Nat.smoothNumbersUpTo (N^2) k) ≤ 2^#k.primesBelow * #(Nat.smoothNumbersUpTo N k) := by
  let f := fun z : Finset ℕ × ℕ => z.2^2 * z.1.prod id
  let S := k.primesBelow.powerset ×ˢ Nat.smoothNumbersUpTo N k
  have hs : Nat.smoothNumbersUpTo (N^2) k ⊆ S.image f := by
    intro n hn
    obtain ⟨hle,hs⟩ := Nat.mem_smoothNumbersUpTo.mp hn
    obtain ⟨s,h,m,hm⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers hs
    have hd : m ∣ n := by rw [hm,sq,mul_assoc]; exact dvd_mul_right _ _
    have h2 : m^2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.ne_zero_of_mem_smoothNumbers hs)) (hm.symm ▸ dvd_mul_right _ _)
    exact mem_image.mpr ⟨(s,m),mem_product.mpr ⟨h,Nat.mem_smoothNumbersUpTo.mpr
      ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (h2.trans hle),
        Nat.mem_smoothNumbers_of_dvd hs hd⟩⟩,hm.symm⟩
  refine ((card_le_card hs).trans card_image_le).trans_eq ?_
  unfold S
  rw [card_product,card_powerset]

theorem smooth_iter (N k r : ℕ) :
    #(Nat.smoothNumbersUpTo (N^(2^r)) k) ≤ 2^(#k.primesBelow*r) * N := by
  induction r with
  | zero =>
    simp only [pow_zero,pow_one,mul_zero,one_mul]
    have hs : Nat.smoothNumbersUpTo N k ⊆ Icc 1 N := by
      intro n hn
      obtain ⟨h,h'⟩ := Nat.mem_smoothNumbersUpTo.mp hn
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers h'),h⟩
    simpa using card_le_card hs
  | succ r ih =>
    rw [pow_succ, pow_mul]
    refine (smooth_step _ k).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
    rw [← mul_assoc,← pow_add,Nat.mul_succ,add_comm]

def dictBits (n : ℕ) := n / 1099511627776

def dictDepth (n : ℕ) := 42 + Nat.log 2 (Nat.log 2 n + 1)

/-- All prime factors below this prime may occur for free. -/
noncomputable def roughStart (n : ℕ) := Nat.nth Nat.Prime (dictBits n / dictDepth n)

theorem dict_height {n : ℕ} (hn : 0 < dictBits n) :
    n.factorial ≤ (2^dictBits n)^(2^dictDepth n) := by
  have ha : n ≤ 2^41 * dictBits n := by unfold dictBits at *; norm_num; omega
  have hb := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 n + 1)).le
  have hc := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left hc n).trans ?_)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul hb ha).trans_eq ?_
  unfold dictDepth
  rw [pow_succ,pow_add,show (2:ℕ)^42 = 2^41 * 2 by norm_num]
  ring

theorem dict_smooth {n : ℕ} (hn : 0 < dictBits n) :
    #(Nat.smoothNumbersUpTo n.factorial (roughStart n)) ≤ 2^(2*dictBits n) := by
  have hs : Nat.smoothNumbersUpTo n.factorial (roughStart n) ⊆
      Nat.smoothNumbersUpTo ((2^dictBits n)^(2^dictDepth n)) (roughStart n) := by
    intro t ht
    rw [Nat.mem_smoothNumbersUpTo] at ht ⊢
    exact ⟨ht.1.trans (dict_height hn),ht.2⟩
  refine (card_le_card hs).trans ((smooth_iter _ _ _).trans ?_)
  rw [roughStart,Nat.primesBelow_card_eq_primeCounting',Nat.primeCounting'_nth_eq,
    ← pow_add,two_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

end Bernoulli
