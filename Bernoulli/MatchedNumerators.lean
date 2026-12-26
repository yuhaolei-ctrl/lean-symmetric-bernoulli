module

public import Bernoulli.Denominators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancelling an anchor in a sum of two rank-one forms
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

/-- Rank-one numerators after passage to a common denominator. -/
structure Anchored (d : ℕ) (P Q : J → J → ℤ) (o : J) : Prop where
  positive : 0 < d
  left : ∀ i j, P i o * P j o = P o o * P i j
  right : ∀ i j, Q i o * Q j o = Q o o * Q i j
  self : ∀ i, (d:ℤ) ∣ P i i + Q i i
  cancel : ∀ k : ℤ, (d:ℤ) ∣ P o o * k → (d:ℤ) ∣ k

namespace Anchored

variable {P Q : J → J → ℤ} {o : J} (h : Anchored d P Q o)
include h

theorem residue (i j : J) :
    (d:ℤ) ∣ P o o * (P i j + Q i j) - (P i o * P j o - Q i o * Q j o) := by
  rw [h.left,h.right,show P o o * (P i j + Q i j) - (P o o * P i j - Q o o * Q i j) =
    (P o o + Q o o) * Q i j by ring]
  exact dvd_mul_of_dvd_left (h.self o) _

theorem diagonal (i : J) : (d:ℤ) ∣ (P i o - Q i o) * (P i o + Q i o) := by
  have he := dvd_sub (dvd_mul_of_dvd_right (h.self i) (P o o)) (h.residue i i)
  rw [sub_sub_cancel] at he
  convert he using 1
  ring

theorem matched (i j : J)
    (he : Int.gcd d (P i o - Q i o) = Int.gcd d (P j o - Q j o)) :
    (d:ℤ) ∣ 2 * (P i j + Q i j) := by
  have hu := bilinear_gcd (h.diagonal i) (h.diagonal j) he
  have hh := dvd_mul_of_dvd_right (h.residue i j) 2
  rw [mul_sub] at hh
  apply h.cancel
  rw [mul_left_comm]
  exact (dvd_sub_left hu).mp hh

theorem encode (hD : d ∈ D.divisors) :
    ∃ f : J → D.divisors, ∀ i j, f i = f j → (d:ℤ) ∣ 2 * (P i j + Q i j) := by
  let f (i : J) := Int.gcd (d:ℤ) (P i o - Q i o)
  have he (i : J) : f i ∈ D.divisors := by
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hD
    exact Nat.mem_divisors.mpr ⟨((Int.ofNat_dvd.mp (Int.gcd_dvd_left _ _))).trans hd,hp⟩
  exact ⟨fun i => ⟨_,he i⟩,fun i j hij => h.matched i j (congrArg Subtype.val hij)⟩

end Anchored

end Bernoulli.Reverse
