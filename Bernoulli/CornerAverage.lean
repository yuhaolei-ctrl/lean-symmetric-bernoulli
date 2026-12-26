module

public import Bernoulli.FixedCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform averages with prescribed values of the corner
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

def singleSample (B : Sample I) (x : I → Bool) (a : Bool) := border B (pack a x)

def doubleSample (B : Sample I) (y x : I → Bool) (a b c : Bool) :=
  border (singleSample B y a) (pack c (pack b x))

def bitSplit (I : Type) : (Unit ⊕ I → Bool) ≃ Bool × (I → Bool) where
  toFun u := (u (inl ()),cross u)
  invFun p := pack p.1 p.2
  left_inv := pack_cross
  right_inv _ := rfl

theorem average_bit (f : Ω → Bool → ℝ) (hf : ∀ x b, 0 ≤ f x b) (a : Bool) :
    mean (fun x => f x a) ≤ 2 * mean (fun x => mean (f x)) := by
  rw [← mean_const_mul]
  apply mean_mono
  intro x
  rw [mean_bits]
  cases a <;> linarith only [hf x true,hf x false]

theorem single_mean (f : Sample (Unit ⊕ I) → ℝ) (hf : ∀ A, 0 ≤ f A) (a : Bool) :
    mean (fun B => mean (fun x => f (singleSample B x a))) ≤ 2 * mean f := by
  rw [mean_border,← mean_const_mul]
  apply mean_mono
  intro B
  exact average_bit (fun x b => f (singleSample B x b)) (fun _ _ => hf _) a

theorem pack_mean (f : (Unit ⊕ I → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) (a : Bool) :
    mean (fun x => f (pack a x)) ≤ 2 * mean f := by
  have he := mean_equiv (bitSplit I) (f := f) (g := fun p => f (pack p.1 p.2))
    (fun x => by rw [← show (bitSplit I).symm ((bitSplit I) x) =
      pack ((bitSplit I) x).1 ((bitSplit I) x).2 from rfl,Equiv.symm_apply_apply])
  rw [he,mean_prod (fun b x => f (pack b x)),mean_comm]
  exact average_bit (fun x b => f (pack b x)) (fun _ _ => hf _) a

theorem double_mean (f : Sample (Twice I) → ℝ) (hf : ∀ A, 0 ≤ f A) (a b c : Bool) :
    mean (fun B => mean (fun y => mean (fun x => f (doubleSample B y x a b c)))) ≤
      8 * mean f := by
  let g (A : Sample (Unit ⊕ I)) (z) := f (singleSample A z c)
  have h1 := single_mean (fun A : Sample (Unit ⊕ I) => mean (fun x => g A (pack b x)))
    (fun _ => mean_nonneg fun _ => hf _) a
  have h2 : mean (fun A => mean (fun x => g A (pack b x))) ≤
      2 * mean (fun A => mean (g A)) := by
    rw [← mean_const_mul]
    exact mean_mono fun A => pack_mean (g A) (fun _ => hf _) b
  have h3 : mean (fun A => mean (g A)) ≤ 2 * mean f := single_mean f hf c
  refine h1.trans ?_
  linarith only [h2,h3]

theorem shell_trouble (hn : 68719476736 ≤ n) :
    mean (fun B : Sample (Fin n) => mean (fun y => prob (fun x =>
      Trouble (linearBits n) (shell B y x)))) ≤ 8 * (47/100:ℝ)^n := by
  simp_rw [prob_eq_mean]
  refine (double_mean (fun A : Sample (Twice (Fin n)) => ind (Trouble (linearBits n) A))
    (fun _ => ind_nonneg _) false false false).trans ?_
  rw [← prob_eq_mean]
  exact mul_le_mul_of_nonneg_left (trouble_tail hn) (by norm_num)

end Bernoulli.Exchange
