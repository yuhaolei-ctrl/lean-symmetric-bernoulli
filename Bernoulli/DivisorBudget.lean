module

public import Bernoulli.PrimeBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the number of prime factors to a bound on the divisor function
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

theorem divisor_power {b : ℕ} (hb : 0 < b) (hd : b ≤ 2^s) :
    #b.divisors ≤ (s+1)^#b.primeFactors := by
  rw [Nat.card_divisors hb.ne']
  apply prod_le_pow_card
  intro p hp
  have hu := (Nat.mem_primeFactors.mp hp).1
  have hv := Nat.le_of_dvd hb ((hu.pow_dvd_iff_le_factorization hb.ne').mpr
    (le_refl (b.factorization p)))
  exact Nat.succ_le_succ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.pow_le_pow_left hu.two_le _).trans hv).trans hd))

theorem disc_relabel {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ I)
    (B : Sample I) : disc (relabel e B) = disc B := by
  change ((intBits B).submatrix e e).det.natAbs = _
  rw [det_submatrix_equiv_self]
  rfl

namespace Zone
variable (wz : Zone n l u)
include wz

theorem disc_height (B : Sample (Unit ⊕ Fin n)) : disc B ≤ 2^(n*2^(2*u)) := by
  rw [← disc_relabel (firstEquiv n).symm]
  refine (intBits_det_le _).trans ((Nat.factorial_le_pow _).trans
    ((Nat.pow_le_pow_left wz.base.hi (n+1)).trans ?_))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hn : n+1 ≤ n * 2 := by have := wz.huge; omega
  refine (Nat.mul_le_mul wz.base.mid hn).trans ?_
  rw [mul_comm (2^u),mul_assoc,two_mul u,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := wz.tiny; omega))

theorem factor_height : n*2^(2*u)+1 ≤ 2^(2^(2*u)) := by
  have he := Nat.mul_lt_mul_of_pos_right wz.base.hi (by positivity : 0 < 2^(2*u))
  rw [← pow_add] at he
  apply (Nat.succ_le_of_lt he).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [two_mul u,pow_add]
  have ha := Nat.lt_two_pow_self (n := u)
  have hd := Nat.mul_le_mul_left (2^u) (by have := wz.tiny; omega : 3 ≤ 2^u)
  have hh := wz.base.mid
  omega

theorem divisor_bound {b : ℕ} (hb : 0 < b) (hd : b ≤ 2^(n*2^(2*u)))
    (hf : #b.primeFactors ≤ 3 * slots n u 6) :
    #b.divisors ≤ 2^slots n u 3 := by
  refine (divisor_power hb hd).trans ((Nat.pow_le_pow_left wz.factor_height _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ hf).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ ?_).trans (multiple_slots n u 3 3)
  rw [show 3*u=2*u+u by omega,pow_add]
  exact Nat.mul_le_mul_left _ (by have := wz.tiny; omega)

theorem divisors_border (B : Sample (Fin n)) (x : Fin n → Bool) (b : Bool)
    (hb : ¬BitSingular B) (hc : ¬BitSingular (border B (pack b x)))
    (hg : cyclicIndex B (intCol x) ≤ limit n u)
    (ht : #(recent (cutoff n u) (disc B) (disc (border B (pack b x)))) < limit n u) :
    #(disc (border B (pack b x))).divisors ≤ 2^slots n u 3 := by
  have hd := Nat.pos_of_ne_zero (disc_ne_zero.mpr hc)
  exact wz.divisor_bound hd (wz.disc_height _) (split_factors hd (wz.disc_height _)
    (cyclic_pos hb _) hg (fun _ hp => shared_factor hp) ht)

end Zone

end Bernoulli.Frame
