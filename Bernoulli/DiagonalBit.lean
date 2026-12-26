module

public import Bernoulli.RegularCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diagonal bit eliminates the frequency of exact order two
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

variable {A : Matrix I I (ZMod q)} {b : Vec I q} {g : Vec I q → ℂ}
variable {K M δ : ℝ}

open Arc

variable {J : Finset I} {r : ZMod q} {c : Vec I q} {P : (I → Bool) → ℂ}

theorem exceptional_mode {r : ZMod q} (hr : r ≠ 0) (he : 2*r = 0) :
    Cube.half r = 0 := by
  have hn : stdAddChar r ≠ 1 := by
    rw [← (stdAddChar (N := q)).map_zero_eq_one]
    exact injective_stdAddChar.ne hr
  have hz : (1 + stdAddChar r)*(stdAddChar r - 1) = 0 := by
    rw [show (1 + stdAddChar r)*(stdAddChar r-1) = stdAddChar r * stdAddChar r -1 by ring,
      ← AddChar.map_add_eq_mul,← two_mul,he,AddChar.map_zero_eq_one,sub_self]
  rw [Cube.half,(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn),zero_div]

theorem bit_avg (r d : ZMod q) :
    cmean (fun b => stdAddChar (r*(d+pick 1 b))) = stdAddChar (r*d) * Cube.half r := by
  simp only [mul_add,AddChar.map_add_eq_mul,cmean_mul]
  simp [cmean,Cube.half,add_comm]

namespace Test

variable (T : Test A)

noncomputable def integrate (c : Vec I q) (d : ZMod q) (P : (I → Bool) → ℂ) :=
  cmean (fun x => (mean (fun b => T.val (column c x) (d+pick 1 b)):ℂ) * P x)

theorem expansion (c : Vec I q) (d : ZMod q) (P : (I → Bool) → ℂ) :
    T.integrate c d P =
      ∑ r : ZMod q, cmean (T.block r c P) * (stdAddChar (r*d) * Cube.half r) := by
  have he (x : Vec I q) (a : ZMod q) :
      (T.val x a:ℂ) = ∑ r, T.mode r x * stdAddChar (r*a) :=
    decode (fun b => (T.val x b:ℂ)) a
  have ho (x : Vec I q) :
      (mean (fun b => T.val x (d+pick 1 b)):ℂ) =
        ∑ r, T.mode r x * (stdAddChar (r*d) * Cube.half r) := by
    rw [← cmean_real]
    simp_rw [he,cmean_sum univ (fun r b => T.mode r x * stdAddChar (r*(d+pick 1 b))),
      cmean_mul,bit_avg]
  unfold integrate
  simp_rw [ho,sum_mul]
  rw [cmean_sum univ (fun r x => T.mode r (column c x) *
    (stdAddChar (r*d)*Cube.half r) * P x)]
  exact sum_congr rfl fun r _ => by
    rw [← avg_mul]
    exact congrArg cmean (funext fun x => mul_right_comm _ _ _)

theorem integrate_bound (c : Vec I q) (d : ZMod q) (P : (I → Bool) → ℂ)
    (U : ZMod q → ℝ) (hu : ∀ r, 0 ≤ U r)
    (h : ∀ r : ZMod q, r = 0 ∨ 2*r ≠ 0 → ‖cmean (T.block r c P)‖ ≤ U r) :
    ‖T.integrate c d P‖ ≤ ∑ r, U r := by
  rw [T.expansion]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro r _
  by_cases hr : r = 0 ∨ 2*r ≠ 0
  · rw [norm_mul,norm_mul,char_norm,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (half_bound _)).trans (h r hr)
  push Not at hr
  rw [exceptional_mode hr.1 hr.2,mul_zero,mul_zero,norm_zero]
  exact hu r

end Test

end Bernoulli.Orbit
