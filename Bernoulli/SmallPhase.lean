module

public import Bernoulli.NetPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring exact modular equations between two rounded columns
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

variable {J : Finset (Fin n)} {k : ℕ} {A : Sample (Fin n)}

noncomputable def gap (x : ZMod q) : ℝ := ‖1-stdAddChar x‖

@[simp] theorem gap_zero : gap (0:ZMod q) = 0 := by simp [gap]

theorem gap_add (x y : ZMod q) : gap (x+y) ≤ gap x + gap y := by
  rw [gap,gap,gap,AddChar.map_add_eq_mul,show (1:ℂ)-stdAddChar x*stdAddChar y =
    (1-stdAddChar x)+stdAddChar x*(1-stdAddChar y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,char_norm,one_mul]

theorem gap_sub (x y : ZMod q) : gap (x-y) = ‖stdAddChar x-stdAddChar y‖ := by
  have he := AddChar.map_add_eq_mul stdAddChar (x-y) y
  rw [sub_add_cancel] at he
  rw [gap,← mul_one ‖1-stdAddChar (x-y)‖,← char_norm y,← norm_mul,
    sub_mul,one_mul,← he,norm_sub_rev]

theorem gap_sum {I : Type} (S : Finset I) (f : I → ZMod q) :
    gap (∑ i ∈ S, f i) ≤ ∑ i ∈ S, gap (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (gap_add _ _).trans (add_le_add le_rfl ih)

theorem gap_multiple (d : ℕ) (x : ZMod q) : gap (d • x) ≤ (d:ℝ)*gap x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (gap_add _ _).trans (add_le_add ih le_rfl)

noncomputable def width (n l : ℕ) := (n:ℝ)*(16/(resolution l:ℝ))

def Near (l : ℕ) (Y : Fin k → Fin n → ZMod q) (B : Sample (Fin n)) :=
  ∀ i d, gap (walk (Y d) univ (row i B)) ≤ width n l

theorem gap_walk {x y : Fin n → ZMod q} (h : label l x = label l y) (b : Fin n → Bool) :
    gap (walk x univ b - walk y univ b) ≤ width n l := by
  unfold walk
  rw [← sum_sub_distrib]
  refine (gap_sum _ _).trans ?_
  have he (i : Fin n) (_ : i ∈ univ) :
      gap (pick (x i) (b i) - pick (y i) (b i)) ≤ 16/(resolution l:ℝ) := by
    cases b i
    · rw [pick_false,pick_false,sub_self,gap_zero]
      positivity
    rw [pick_true,pick_true,gap_sub]
    exact same_bin (congrFun h i)
  simpa [width] using sum_le_sum he

theorem near_of_label {Y Z : Fin k → Fin n → ZMod q} (h : ∀ d, label l (Y d) = label l (Z d))
    (hz : ∀ d, Z d ∈ Profile.nullGroup q A) : Near l Y A := by
  intro i d
  have he : walk (Z d) univ (row i A) = 0 := by
    rw [← word_dot]
    exact congrFun (Profile.mem_nullGroup.mp (hz d)) i
  simpa only [he,sub_zero] using gap_walk (h d) (row i A)

end Bernoulli.Cube
