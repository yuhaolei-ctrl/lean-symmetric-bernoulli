module

public import Bernoulli.ModeResample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The binary transform after fixing a subset of coordinates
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

omit [Fintype I] [DecidableEq I] in
theorem turn_sum (S : Finset I) (y : I → ℝ) :
    turn (∑ i ∈ S, y i) = ∏ i ∈ S, turn (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using turn_int 0
  | @insert a S ha ih => rw [sum_insert ha,prod_insert ha,turn_add,ih]

omit [DecidableEq I] in
theorem lifted (v : Vec I q) (x : I → Bool) :
    stdAddChar (v ⬝ᵥ wordVec (ZMod q) x) = turn ((Cube.lift ∘ v) ⬝ᵥ wordVec ℝ x) := by
  rw [dotProduct,dotProduct,char_sum,turn_sum]
  refine prod_congr rfl fun i _ => ?_
  cases he : x i <;> simp [he,turn_lift,show turn 0 = 1 by simpa using turn_int 0]

theorem piece (J : Finset I) (d : J → Bool) (x : RestBits J) (y : I → ℝ) :
    turn (y ⬝ᵥ wordVec ℝ (joinBits J (x,d))) =
      turn (∑ i : J, pick (y i.val) (d i)) *
        ∏ i : {j // j ∉ J}, turn (pick (y i.val) (x i)) := by
  rw [dotProduct_comm,word_dot,walk,← sum_add_sum_compl J,turn_add]
  congr 1
  · congr 1
    rw [sum_subtype J (fun i => (Iff.rfl : i ∈ J ↔ i ∈ J))]
    exact sum_congr rfl fun i _ => by simp [join_apply,i.property]
  rw [sum_subtype Jᶜ (fun i => mem_compl),turn_sum]
  exact prod_congr rfl fun i _ => by simp [join_apply,i.property]

theorem slice_norm (J : Finset I) (d : J → Bool) (y : I → ℝ) :
    ‖cmean (fun x : RestBits J => turn (y ⬝ᵥ wordVec ℝ (joinBits J (x,d))))‖ =
      ‖swing (Jᶜ) y‖ := by
  simp_rw [piece,cmean_mul]
  rw [norm_mul,turn_norm,one_mul,cmean_pi
    (fun (i : {j // j ∉ J}) b => turn (pick (y i.val) b))]
  have ht : turn 0 = 1 := by simpa using turn_int 0
  rw [swing,prod_subtype Jᶜ (fun i => mem_compl)]
  congr 1
  exact prod_congr rfl fun i _ => by simp [cmean,ht,add_comm]

theorem mod_slice (J : Finset I) (d : J → Bool) (v c : Vec I q) :
    ‖cmean (fun x => stdAddChar (v ⬝ᵥ slice J c d x))‖ = ‖fan (Jᶜ) v‖ := by
  simp only [slice,column,dotProduct_add,AddChar.map_add_eq_mul,lifted,cmean_mul]
  rw [norm_mul,char_norm,one_mul,slice_norm,swing_lift]

end Bernoulli.Orbit
