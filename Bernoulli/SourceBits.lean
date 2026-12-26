module

public import Bernoulli.NoAnomaly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary columns and the eight corners in the source distribution
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open Filter
set_option exponentiation.threshold 3000
variable {N : ℕ}
variable {v' v₀ : ℕ} {U : Sample (Twice (Fin n))} {j : Twice (Fin n)}
variable {Y Z : Twice (Fin n) → ℝ}

def baseData (A : Sample (Twice I)) : Base I :=
  (core (core A),cross (row (inl ()) (core A)),cross (cross (row (inl ()) A)))

def selfL (A : Sample (Twice I)) := A s(left,left)
def selfR (A : Sample (Twice I)) := A s(right,right)
def mutualBit (A : Sample (Twice I)) := A s(right,left)

omit [Fintype I] [DecidableEq I] in
theorem base_back (A : Sample (Twice I)) :
    doubleSample (baseData A).1 (baseData A).2.1 (baseData A).2.2
      (selfL A) (mutualBit A) (selfR A) = A := by
  let x := row (inl ()) A
  let y := row (inl ()) (core A)
  change border (border (core (core A)) (pack (y (inl ())) (cross y)))
    (pack (x (inl ())) (pack (cross x (inl ())) (cross (cross x)))) = A
  rw [pack_cross,pack_cross,pack_cross]
  unfold y x
  rw [border_core,border_core]

omit [Fintype I] [DecidableEq I] in
theorem base_double (B : Sample I) (x y : I → Bool) (f a g : Bool) :
    baseData (doubleSample B x y f a g) = (B,x,y) := by
  simp only [doubleSample,singleSample,baseData,core_border,row_border]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem corner_double (B : Sample I) (x y : I → Bool) (f a g : Bool) :
    intBits (doubleSample B x y f a g) = corner f (pick 1 a) g (B,x,y) := by
  rw [doubleSample,intBits_border,lower_at]
  have he : wordVec ℤ (pack a y) = Reverse.attach (pick 1 a) (intCol y) := by
    funext i
    cases i <;> rfl
  rw [he]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem base_corner (A : Sample (Twice I)) :
    intBits A = corner (selfL A) (pick 1 (mutualBit A)) (selfR A) (baseData A) :=
  (congrArg intBits (base_back A)).symm.trans (corner_double _ _ _ _ _ _)

theorem mean_pack (f : (Unit ⊕ I → Bool) → ℝ) :
    mean f = mean (fun x => mean (fun b => f (pack b x))) := by
  rw [mean_equiv (bitSplit I) (f := f) (g := fun z => f (pack z.1 z.2))
    (fun x => congrArg f (pack_cross x).symm),mean_prod (fun b x => f (pack b x)),mean_comm]

theorem double_average (f : Sample (Twice I) → ℝ) :
    mean f = mean (fun B => mean (fun x => mean (fun a => mean (fun y =>
      mean (fun b => mean (fun c => f (doubleSample B x y a b c))))))) := by
  rw [mean_border,mean_border]
  exact congrArg mean (funext fun B => congrArg mean (funext fun x =>
    congrArg mean (funext fun a => mean_pack (fun y => mean (fun c =>
      f (singleSample (singleSample B x a) y c))))))

theorem base_prob (H : Columns n) :
    prob (fun A => H (baseData A).1 (baseData A).2.1 (baseData A).2.2) = cost H := by
  rw [prob_eq_mean,double_average]
  simp only [base_double,mean_const,cost,prob_eq_mean]

end Bernoulli.Exchange
