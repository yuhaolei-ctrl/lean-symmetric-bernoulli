module

public import Bernoulli.FrameScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Room for the Fourier estimates throughout the chain
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

open Real

variable {l u : ℕ} {B : Sample I}

variable {z : ℝ} {v : ℕ}

open Filter

variable {i b r D : ℕ}

namespace Zone
variable (w : Zone n l u)
include w

theorem minor_size (hr : n ≤ 8*r) (hr' : r ≤ n) : digits r ≤ l ∧ l ≤ digits r + 4 := by
  have hp : 0 < n := (by positivity : 0 < 2^(20000*u)).trans_le w.large
  have hlo := w.base.lo
  have hhi := w.base.hi
  have hdl := digits_lower (by omega : 0 < r)
  have hdu := digits_upper r
  constructor
  · by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ digits r by omega)
    rw [pow_succ] at he
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  omega

theorem minor_window (hr : n ≤ 8*r) (hr' : r ≤ n) (hi : 1 ≤ i) (hi' : i ≤ 50) :
    Window r (digits r) (i*u) := by
  have hp : 0 < n := (by positivity : 0 < 2^(20000*u)).trans_le w.large
  obtain ⟨ha,hb⟩ := w.minor_size hr hr'
  have he := Nat.le_mul_of_pos_left u hi
  refine ⟨digits_lower (by omega),digits_upper _,w.base.small.trans he,
    (ha.trans w.base.mid).trans (Nat.pow_le_pow_right (by decide) he),?_⟩
  have hu := w.ample
  have hw := w.deep.gap
  have hd : (i*u)^2 ≤ (50*u)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right u hi') _
  rw [mul_pow] at hw
  rw [mul_pow 50] at hd
  have : 1 ≤ u^2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem tiny : 1000000000 ≤ 2^u :=
  (by decide : 1000000000 ≤ 2^30).trans (Nat.pow_le_pow_right (by decide) (by have := w.ample; omega))

theorem orbit_size (hr : n ≤ 8*r) (hr' : r ≤ n) :
    Orbit.Size r (digits r) u (slots n u 20) := by
  have hw : Window r (digits r) u := by
    simpa only [one_mul] using w.minor_window hr hr' le_rfl (by decide)
  have hl : digits r ≤ slots n u 20 := (hw.mid.trans (w.room (by decide)))
  have hab : 1000000000 * slots n u 20 * 2^(12*u) ≤ n := by
    rw [mul_comm 1000000000,mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.div_mul_le_self n (2^(20*u)))
    refine (Nat.mul_le_mul_right _ w.tiny).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : 1000000000 * slots n u 20 * 2^(12*u) ≤ 8*r := hab.trans hr
  have hj : 1000000000 * (slots n u 20 * 2^(3*u)) ≤ 8*r := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega :
      3*u ≤ 12*u))).trans hk
  have h0 := Nat.le_mul_of_pos_right (slots n u 20) (by positivity : 0 < 2^(3*u))
  have hs : Arc.Range r (digits r) u (slots n u 20) := ⟨hw,by omega,hl⟩
  refine ⟨hs,by omega,?_⟩
  have hc := hk.trans (Nat.mul_le_mul_left _ hs.width)
  rw [← mul_assoc 8] at hc
  have := Nat.le_of_mul_le_mul_right hc (by positivity)
  omega

end Zone

end Bernoulli.Frame
