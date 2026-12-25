module

public import Bernoulli.GridHeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The logarithmic cost of the coordinate projections
-/

@[expose] public section

namespace Bernoulli.Parity

open Finset

theorem choose_log (n r : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    Real.log (n.choose r : ℝ) ≤ (r:ℝ) * (1 + Real.log ((n:ℝ)/r)) := by
  have hp : 0 < n := lt_of_lt_of_le hr hn
  have ht : 0 < n.choose r := Nat.choose_pos hn
  let a : ℝ := (r:ℝ)/n
  have ha : 0 < a := by unfold a; positivity
  have hi : a^r * (n.choose r:ℝ) ≤ (a+1)^n := by
    rw [add_pow]
    have hh := single_le_sum (s := range (n+1))
      (f := fun m => a^m * 1^(n-m) * (n.choose m:ℝ)) (fun i _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hn))
    simpa only [one_pow,mul_one] using hh
  have h := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  have h' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show (0:ℝ) < a+1 by positivity)) (Nat.cast_nonneg (α := ℝ) n)
  have he : (n:ℝ)*(a+1-1) = r := by
    rw [add_sub_cancel_right]
    unfold a
    field_simp
  rw [he] at h'
  rw [show (n:ℝ)/r = a⁻¹ by rw [show a = _ from rfl,inv_div],Real.log_inv]
  linarith only [h,h']

variable {I J U : Type} [Fintype I] [Finite U] [Nonempty U]
  {S : Set J} {x : J → I → ℤ} {K R : ℕ}

def width (r K R : ℕ) : ℕ := 2*(r*(2*K)+R)+1

theorem packed_det (hx : ∀ j i, |x j i| ≤ (K:ℤ))
    (v : U → lattice x S) (hi : Function.Injective v)
    (hb : ∀ t i, |(v t).val i| ≤ (R:ℤ)) :
    let r := Module.finrank ℤ (lattice x S)
    sqvol (lattice x S) ≤ ((Fintype.card I).choose r:ℤ) *
      ((width r K R ^ r / Nat.card U:ℕ):ℤ)^2 := by
  classical
  let L := lattice x S
  let e := Module.finBasis ℤ L
  let r := Module.finrank ℤ L
  change sqvol L ≤ ((Fintype.card I).choose r:ℤ) * ((width r K R ^ r / Nat.card U:ℕ):ℤ)^2
  rw [← frame_sqvol e,← Fintype.card_fin r]
  refine gram_minors_bound (frame e) ?_
  intro u
  apply (Nat.le_div_iff_mul_le (Nat.card_pos : 0 < Nat.card U)).mpr
  exact lattice_minor_bound hx e u v hi hb

end Bernoulli.Parity
