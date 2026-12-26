module

public import Bernoulli.BinaryFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonality under a nonnegative Fourier weight
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open ZMod

variable {q : ℕ} [NeZero q] {I : Type}

noncomputable def coeff (W : ZMod q → ℝ) (t : ZMod q) : ℂ :=
  cmean (fun a => W a * stdAddChar (a*t))

theorem coeff_zero (W : ZMod q → ℝ) : coeff W 0 = (mean W:ℂ) := by
  simp [coeff,cmean_real]

theorem cross_series {Ω : Type} [Fintype Ω] (W : Ω → ℂ) (S : Finset I)
    (y : Ω → I → ZMod q) :
    cmean (fun x => W x * ((‖fan S (y x)‖^2:ℝ):ℂ)) =
      (∑ a ∈ S.powerset, ∑ b ∈ S.powerset,
        cmean (fun x => W x * stdAddChar ((∑ i ∈ a, y x i) - ∑ i ∈ b, y x i)))
          / (2^#S)^2 := by
  let f := fun a b x => W x * stdAddChar ((∑ i ∈ a, y x i) - ∑ i ∈ b, y x i)
  simp only [square_sum,← mul_div_assoc,mul_sum]
  rw [cmean_div _ _,cmean_sum _ (fun a x => ∑ b ∈ S.powerset, f a b x)]
  simp_rw [cmean_sum S.powerset (f _)]
  rfl

theorem weighted_fan (W : ZMod q → ℝ) (S : Finset I) (v z : I → ZMod q) (p : ℤ)
    (h : ∀ a ∈ S.powerset, ∀ b ∈ S.powerset, a ≠ b →
      coeff W (p • ((∑ i ∈ a, v i) - ∑ i ∈ b, v i)) = 0) :
    mean (fun x => W x * ‖fan S (fun i => p • (x * v i) + z i)‖^2) =
      mean W / 2^#S := by
  classical
  let y := fun x i => p • (x * v i) + z i
  let f := fun a b => cmean (fun x => (W x:ℂ) *
    stdAddChar ((∑ i ∈ a, y x i) - ∑ i ∈ b, y x i))
  have he (a) (ha : a ∈ S.powerset) : ∑ b ∈ S.powerset, f a b = (mean W:ℂ) := by
    rw [sum_eq_single_of_mem a ha]
    · simp [f,cmean_real]
    intro b hb hba
    have h1 (x : ZMod q) : (∑ i ∈ a, y x i) - ∑ i ∈ b, y x i =
        ((∑ i ∈ a, z i) - ∑ i ∈ b, z i) +
          x * (p • ((∑ i ∈ a, v i) - ∑ i ∈ b, v i)) := by
      simp only [y,sum_add_distrib,← mul_sum,zsmul_eq_mul]
      ring
    unfold f
    simp only [h1,AddChar.map_add_eq_mul]
    simp_rw [mul_left_comm (W _:ℂ) (stdAddChar ((∑ i ∈ a, z i) - ∑ i ∈ b, z i))]
    rw [cmean_mul,← coeff,h a ha b hb (Ne.symm hba),mul_zero]
  apply Complex.ofReal_injective
  rw [← cmean_real]
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [cross_series (fun x => (W x:ℂ)) S y,sum_congr rfl he,sum_const,card_powerset]
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp

end Bernoulli.Cube
