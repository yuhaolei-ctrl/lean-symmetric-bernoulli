module

public import Bernoulli.DatumTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive denominators and matching divisors
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}

noncomputable def den (x : ℝ) := (Submodule.IsPrincipal.generator (Whole.denominator x)).natAbs

theorem den_mul : Whole ((m:ℝ)*x) ↔ (den x:ℤ) ∣ m := by
  rw [Whole.denominator_iff,den,Int.natAbs_dvd]

theorem den_nat : Whole ((d:ℝ)*x) ↔ den x ∣ d := by
  rw [← Int.cast_natCast,den_mul,Int.ofNat_dvd]

theorem den_whole (x : ℝ) : Whole ((den x:ℝ)*x) := den_nat.mpr dvd_rfl

theorem den_cancel (hd : den x = d) (hp : 0 < d)
    (he : (m:ℝ) = (d:ℝ)*x) (hv : (d:ℤ) ∣ m*k) :
    (d:ℤ) ∣ k := by
  rw [← hd,← den_mul]
  obtain ⟨j,hj⟩ := hv
  refine ⟨j,mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) ?_⟩
  have hh := congrArg (Int.cast (R := ℝ)) hj
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,he] at hh
  exact hh.symm.trans (by ring)

theorem integer_multiple (hp : 0 < d) (he : (m:ℝ) = (d:ℝ)*x) :
    (d:ℤ) ∣ m ↔ Whole x := by
  constructor
  · rintro ⟨v,hv⟩
    rw [hv,Int.cast_mul,Int.cast_natCast] at he
    exact ⟨v,mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) he⟩
  rintro ⟨v,rfl⟩
  exact ⟨v,Int.cast_injective (α := ℝ) (by rw [he,Int.cast_mul,Int.cast_natCast])⟩

theorem shared_product (h : m ∣ i*j) (he : Int.gcd m i = Int.gcd m k) :
    m ∣ k*j := by
  have hh : m ∣ (Int.gcd m i:ℤ)*j := by
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm i]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left h _)
  rw [he] at hh
  obtain ⟨a,ha⟩ := Int.gcd_dvd_right m k
  exact dvd_trans hh ⟨a,by rw [mul_right_comm _ j,← ha]⟩

theorem bilinear_gcd (h : m ∣ (i-j)*(i+j)) (h' : m ∣ (u-v)*(u+v))
    (he : Int.gcd m (i-j) = Int.gcd m (u-v)) :
    m ∣ 2*(i*u-j*v) := by
  have hh := dvd_add (shared_product h he) (shared_product h' he.symm)
  convert hh using 1
  ring

end Bernoulli.Reverse
