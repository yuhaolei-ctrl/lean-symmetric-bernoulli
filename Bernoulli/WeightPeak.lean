module

public import Bernoulli.WeightFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weight above the cutoff forces all the chosen equations into short arcs
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

def Narrow (U : Parity.Grid (Fin n)) (l : ℕ) (y : Fin n → ZMod q) :=
  ∀ i, ‖1-stdAddChar (pairing y (rows U i))‖ ≤ 1/(resolution l:ℝ)

theorem row_weight (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ)
    (a : ZMod q) (i : Fin (tested n)) :
    weight v U l a ≤ (‖half (a * pairing v (rows U i))‖^2)^(repeats l) := by
  let S : Finset (Checks n l) := {i} ×ˢ univ
  refine (pow_le_pow_left₀ (norm_nonneg _) (fan_sub (subset_univ S) (phase v U l a)) 2).trans ?_
  rw [fan,norm_prod,← prod_pow]
  simp [S,phase]

theorem Scale.res_large (w : Scale n l u) :
    100*((n:ℝ)*l+1) ≤ (resolution l:ℝ)^2 := by
  have hr : n^2 ≤ resolution l := by
    refine (Nat.pow_le_pow_left w.window.hi.le _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega : l*2 ≤ (10^13+4)*l)
  have hh : (n:ℝ)^2 ≤ resolution l := by exact_mod_cast hr
  have ht := mul_le_mul_of_nonneg_right w.ln' (Nat.cast_nonneg (α := ℝ) n)
  have hb : (10^70:ℝ) ≤ resolution l := by nlinarith only [w.hn,hh]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (resolution l)),
    hb,ht,hh]

theorem narrow_of_weight (w : Scale n l u) {a : ZMod q}
    (ha : exp (-(n:ℝ)*l) / 2 ≤ weight v U l a) : Narrow U l (a • v) := by
  intro i
  rw [← pairing_mul]
  let x := a * pairing v (rows U i)
  by_contra! h
  have he : ‖half x‖^2 ≤ exp (-‖1-stdAddChar x‖^2/4) := by
    rw [half_square]
    linarith only [add_one_le_exp (-‖1-stdAddChar x‖^2/4)]
  have ht := (ha.trans (row_weight _ _ _ _ i)).trans (pow_le_pow_left₀ (sq_nonneg _) he _)
  have hr : (0:ℝ) < resolution l := Nat.cast_pos.mpr (res_pos l)
  have hs : 1 ≤ (resolution l:ℝ)^2 * ‖1-stdAddChar x‖^2 := by
    rw [← mul_pow]
    exact one_le_pow₀ (by rw [mul_comm]; exact ((div_lt_iff₀ hr).mp h).le)
  rw [← exp_nat_mul,repeats,Nat.cast_pow] at ht
  have hu : exp (-(n:ℝ)*l - 1) ≤ exp (-(n:ℝ)*l) / 2 := by
    rw [exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
      (by linarith only [add_one_le_exp 1])
  have hh := exp_le_exp.mp (hu.trans ht)
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (resolution l:ℝ)),w.res_large,hh,
    show 0 ≤ (n:ℝ)*l by positivity]

end Bernoulli.Cube
