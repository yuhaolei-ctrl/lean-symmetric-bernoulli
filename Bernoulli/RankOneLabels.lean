module

public import Bernoulli.MatchedNumerators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral self-pairings of a binary form
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

noncomputable def axis (c : ℝ) (f : J → ℤ) (i j : J) : ℝ :=
  (f i:ℝ) * f j * c

theorem cross_axis {f : J → ℤ} (h : ∀ i, Whole ((d:ℝ)*axis c f i i)) (i j : J) :
    Whole ((d:ℝ)*axis c f i j) := by
  have hh (i) : Whole ((f i:ℝ)^2*((d:ℝ)*c)) := by
    convert h i using 1
    unfold axis
    ring
  convert Whole.cyclic (hh i) (hh j) using 1
  unfold axis
  ring

theorem axis_product {P : J → J → ℤ} {f : J → ℤ}
    (hp : ∀ i j, (P i j:ℝ) = (d:ℝ)*axis c f i j) (o i j : J) :
    P i o * P j o = P o o * P i j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_mul,hp,axis]
  ring

theorem single_denominator [Nonempty J] {f h : J → ℤ} (hD : d ∈ D.divisors)
    (hd : ∀ i, den (axis a f i i) = d)
    (hs : ∀ i, Whole (axis a f i i + axis b h i i)) :
    ∃ L : J → D.divisors, ∀ i j, L i = L j →
      Whole (2 * (axis a f i j + axis b h i j)) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty J)
  have hp : 0 < d := Nat.pos_of_mem_divisors hD
  have h1 (i) : Whole ((d:ℝ)*axis a f i i) := den_nat.mpr (hd i ▸ dvd_refl d)
  have h2 (i) : Whole ((d:ℝ)*axis b h i i) := by
    have ht := (hs i).scale d
    rw [Int.cast_natCast,mul_add] at ht
    simpa only [add_sub_cancel_left] using ht.sub (h1 i)
  choose P hP using cross_axis h1
  choose Q hQ using cross_axis h2
  have he (i j) : ((P i j + Q i j:ℤ):ℝ) =
      (d:ℝ)*(axis a f i j + axis b h i j) := by rw [Int.cast_add,hP,hQ,mul_add]
  have hh : Anchored d P Q o :=
    ⟨hp,axis_product hP o,axis_product hQ o,
      fun i => (integer_multiple hp (he i i)).mpr (hs i),
      fun _ => den_cancel (hd o) hp (hP o o)⟩
  obtain ⟨L,hL⟩ := hh.encode hD
  refine ⟨L,fun i j hij => (integer_multiple hp ?_).mp (hL i j hij)⟩
  rw [Int.cast_mul,Int.cast_ofNat,he,mul_left_comm]

end Bernoulli.Reverse
