module

public import Bernoulli.InversePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rank-one correction with arbitrary real coefficient
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

open Module Submodule
variable {X : J → Bool → ℤ} {M : ℕ} {H : Matrix J J ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {p q w : I → ℤ} {Y : J → I → ℤ} {Z : J → ℤ}

noncomputable def corrected (A : Mat I) (Y : J → I → ℤ) (Z : J → ℤ) (b : ℝ) :=
  Matrix.of fun i j => pair A (Y i) (Y j) + axis b Z i j

theorem corrected_mixed (A : Mat I) (Y : J → I → ℤ) (Z : J → ℤ) (b : ℝ) (i j k l : J) :
    mixed (corrected A Y Z b) i j k l =
      pair A (Y i - Y k) (Y j - Y l) + ((Z i-Z k:ℤ):ℝ)*((Z j-Z l:ℤ):ℝ)*b := by
  rw [← pair_mixed]
  simp only [mixed,corrected,of_apply,axis,Int.cast_sub]
  ring

abbrev First (A : Mat I) := A.det.natAbs.divisors × A.det.natAbs.divisors

theorem corrected_labels (hs : Aᵀ = A) (ha : A.det ≠ 0) (L : Labels A g)
    (hh : ∀ i, Whole (corrected A Y Z b i i)) :
    ∃ e : J → First A, ∀ i j, e i = e j →
      Whole (((2*g^2:ℕ):ℝ)*corrected A Y Z b i j) := by
  choose p f hf using fun i => L.cover (Y i)
  let a := pair A L.v L.v
  let c := (g:ℝ)^2*b
  have hu (i j : J) : Whole (((g:ℝ)^2)*corrected A Y Z b i j -
      (axis a f i j + axis c Z i j)) := by
    have h := pair_factor hs ha (hf i) (hf j)
    rw [pair_mul,Int.cast_natCast] at h
    convert h using 1
    simp only [corrected,of_apply,axis,a,c]
    ring
  have ht (i : J) : Whole (axis a f i i + axis c Z i i) := by
    apply (hu i i).shift.mp
    rw [← Nat.cast_pow,← Int.cast_natCast]
    exact (hh i).scale _
  obtain ⟨e,he⟩ := two_denominators (Int.natAbs_ne_zero.mpr ha) (pair_den ha L.v L.v) ht
  refine ⟨e,fun i j hij => ?_⟩
  have hw := (hu i j).scale 2
  rw [Int.cast_ofNat,mul_sub] at hw
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_assoc]
  exact hw.shift.mpr (he i j hij)

theorem corrected_code [Nonempty J] (hs : Aᵀ = A) (ha : A.det ≠ 0) (L : Labels A g)
    (hl : ∀ i j, L.label (Y i) = L.label (Y j))
    (hc : ∀ i j, Whole (((2*g^2:ℕ):ℝ)*corrected A Y Z b i j)) :
    ∃ e : J → Fin ((2*g^2)^2), ∀ i k, e i = e k → ∀ j l,
      Whole (mixed (corrected A Y Z b) i j k l) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty J)
  choose p f hf using fun i => L.matched _ _ (hl i o)
  let X (i : J) : Plane := fun h => if h then Z i - Z o else f i
  have hp := L.positive
  apply rectangle_code (X := X) (a := pair A L.v L.v) (b := b) o (by positivity) _ hc
  intro i j
  rw [corrected_mixed]
  simp only [binaryForm,X,Bool.false_eq_true,↓reduceIte,add_sub_add_right_eq_sub]
  exact pair_factor hs ha (hf i) (hf j)

end Bernoulli.Reverse
