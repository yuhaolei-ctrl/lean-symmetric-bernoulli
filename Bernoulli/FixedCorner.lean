module

public import Bernoulli.PartialAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary rows of a two-coordinate extension
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}

def lowerBlock (B : Sample I) (y : I → Bool) (d : ℤ) :=
  augment (intBits B) (intCol y) d

def block (B : Sample I) (y x : I → Bool) (d a b : ℤ) :=
  augment (lowerBlock B y d) (Reverse.attach a (intCol x)) b

def shell (B : Sample I) (y x : I → Bool) :=
  border (border B (pack false y)) (pack false (pack false x))

omit [DecidableEq I] [Fintype I] in
theorem shell_right (B : Sample I) (y x : I → Bool) : visible (shell B y x) right = x := by
  funext i
  rw [visible,shell,right,border_last]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem shell_left (B : Sample I) (y x : I → Bool) : visible (shell B y x) left = y := by
  funext i
  rw [visible,shell,left,ordinary,border_inr,border_last]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem shell_col (B : Sample I) (y x : I → Bool) (i : I) :
    visible (shell B y x) (ordinary i) = row i B := by
  funext j
  rw [visible,shell,ordinary,ordinary,border_inr,border_inr,Sym2.eq_swap]
  rfl

omit [DecidableEq I] [Fintype I] in
theorem block_row (B : Sample I) (y x : I → Bool) (d a b : ℤ) (i : I) (j : Twice I) :
    over (block B y x d a b) (ordinary i) j = binary ℝ (shell B y x) (ordinary i) j := by
  rw [binary_apply]
  change _ = pick 1 (visible (shell B y x) j i)
  rcases j with _|(_|j)
  · change _ = pick 1 (visible (shell B y x) right i)
    rw [shell_right]
    change (intCol x i:ℝ) = pick 1 (x i)
    cases hh : x i <;> simp [intCol,hh]
  · change _ = pick 1 (visible (shell B y x) left i)
    rw [shell_left]
    change (intCol y i:ℝ) = pick 1 (y i)
    cases hh : y i <;> simp [intCol,hh]
  · change ((intBits B i j:ℤ):ℝ) = pick 1 (B s(i,j))
    cases hh : B s(i,j) <;> simp [intBits,hh]

omit [DecidableEq I] in
theorem block_null (hw : over (block B y x d a b) *ᵥ w = 0) :
    Vanish (shell B y x) w := by
  intro i
  refine Eq.trans ?_ (congrFun hw (ordinary i))
  unfold mulVec
  exact congrArg (· ⬝ᵥ w) (funext (block_row B y x d a b i)).symm

theorem orthogonal_bound (hs : Distinct (shell B y x)) (ht : ¬Trouble m (shell B y x))
    (hd : (block B y x d a b).det = 0) (c e : ℤ) :
    prob (fun z => ∀ w : Twice I → ℝ, over (block B y x d a b) *ᵥ w = 0 →
      Orthogonal w c e z) ≤ 4*(1/2:ℝ)^m := by
  obtain ⟨w,hn,hw⟩ := exists_mulVec_eq_zero_iff.mpr
    (show (over (block B y x d a b)).det = 0 by rw [over_det,hd,Int.cast_zero])
  exact (prob_mono (fun _ h => h w hw)).trans (sparse_atom hs ht hn (block_null hw) c e)

end Bernoulli.Exchange
