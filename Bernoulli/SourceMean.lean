module

public import Bernoulli.SourcePass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unmarked first moment on the original bit matrix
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
variable {v t' : ℕ} {f g : Bool}

abbrev Corners := Bool × Bool × Bool

def instantiate (z : Corners) (w : Base I) :=
  doubleSample w.1 w.2.1 w.2.2 z.1 z.2.1 z.2.2

def joinBits (I : Type) : Corners × Base I ≃ Sample (Twice I) where
  toFun p := instantiate p.1 p.2
  invFun A := ((selfL A,mutualBit A,selfR A),baseData A)
  right_inv A := base_back A
  left_inv := by
    rintro ⟨⟨f,a,g⟩,D,r,s⟩
    dsimp only [instantiate]
    rw [base_double]
    simp only [selfL,selfR,mutualBit,doubleSample,singleSample,left,right,
      border_inr,border_first]
    rfl

theorem corner_average (F : Sample (Twice I) → ℝ) :
    mean F = mean (fun z : Corners => mean (fun w => F (instantiate z w))) :=
  (mean_equiv (joinBits I).symm (g := fun p => F (instantiate p.1 p.2))
    (fun A => congrArg F (base_back A).symm)).trans
      (mean_prod (fun z w => F (instantiate z w)))

theorem small_bit (a : Bool) (n : ℕ) :
    |pick (1:ℤ) a| ≤ (Reverse.radius n:ℤ) := by
  have hi : 0 < Reverse.radius n := by unfold Reverse.radius; positivity
  cases a
  · rw [show pick (1:ℤ) false = 0 from rfl,abs_zero]; exact Int.natCast_nonneg _
  rw [show pick (1:ℤ) true = 1 from rfl,abs_one]
  exact_mod_cast hi

theorem source_average (ht : Terminal t' H) (hz : Zone (n+1) (digits (n+1)) t') (l u v : ℕ) :
    mean (fun A => ind (Pass H l u v A) * mass 1 (intBits A)) ≤ 8*(144*exp 17) := by
  rw [corner_average,← mean_const (Ω := Corners) (8*(144*exp 17))]
  apply mean_mono
  rintro ⟨f,a,g⟩
  have h := (ht f g _ (small_bit a n)).weight 1 (Or.inl rfl) (le_of_lt hz.limit_large)
  rw [Nat.cast_one,one_pow,div_one] at h
  refine le_trans (mean_mono ?_) h
  rintro ⟨D,r,s⟩
  rw [instantiate,corner_double]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _ _)
  by_cases hp : Pass H l u v (doubleSample D r s f a g)
  · have he := hp.accepted
    rw [base_double] at he
    rw [ind_of_true hp,ind_of_true he]
  rw [ind_of_false hp]
  exact ind_nonneg _

end Bernoulli.Exchange
