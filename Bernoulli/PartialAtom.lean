module

public import Bernoulli.PartialRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-concentration for reverse columns with fixed special entries
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}

def bar (a b : ℤ) (x : I → Bool) : Twice I → ℤ := Reverse.attach b (Reverse.attach a (intCol x))

def Orthogonal (w : Twice I → ℝ) (a b : ℤ) (x : I → Bool) :=
  realVec (bar a b x) ⬝ᵥ w = 0

omit [DecidableEq I] in
theorem orthogonal_target (h : Orthogonal w a b x) :
    walk w univ (twoPack (false,false,x)) = -((b:ℝ)*w right + (a:ℝ)*w left) := by
  have he : realVec (bar a b x) = Reverse.attach (b:ℝ) (Reverse.attach (a:ℝ) (colVec x)) := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    exact congrFun (real_intCol x) i
  have ht : wordVec ℝ (twoPack (false,false,x)) = pad (pad (colVec x)) := by
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    cases hh : x i <;> simp [wordVec,twoPack,pack,colVec,hh,bit]
  rw [Orthogonal,he,split_dot] at h
  change (b:ℝ)*w right + Reverse.attach (a:ℝ) (colVec x) ⬝ᵥ rest w = 0 at h
  rw [split_dot] at h
  rw [← word_dot,ht,dotProduct_comm,rest_dot,rest_dot,dotProduct_comm]
  change (b:ℝ)*w right + ((a:ℝ)*w left + colVec x ⬝ᵥ rest (rest w)) = 0 at h
  linarith only [h]

theorem ordinary_atom (w : Twice I → ℝ) (a b : ℤ) :
    prob (Orthogonal w a b) ≤ 4 * atom (walk w univ) (-((b:ℝ)*w right + (a:ℝ)*w left)) := by
  let t := -((b:ℝ)*w right + (a:ℝ)*w left)
  let P := fun u => walk w univ (twoPack u) = t
  have hh : prob P = atom (walk w univ) t :=
    prob_equiv (unpackTwo I).symm (fun _ => Iff.rfl)
  rw [← hh]
  have h1 := fix_false (fun i x => P (false,i,x))
  have h2 := fix_false (fun i x => P (i,x))
  refine (prob_mono (fun _ h => orthogonal_target h)).trans (h1.trans ?_)
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem sparse_atom (ha : Distinct A) (ht : ¬Trouble m A)
    (hw : w ≠ 0) (hv : Vanish A w) (a b : ℤ) :
    prob (Orthogonal w a b) ≤ 4*(1/2:ℝ)^m := by
  refine (ordinary_atom w a b).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_comm m]
  refine (atom_sq_le _ _).trans (le_of_not_ge ?_)
  exact fun he => ht ⟨ha,w,hw,hv,he⟩

end Bernoulli.Exchange
