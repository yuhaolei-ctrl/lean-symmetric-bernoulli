module

public import Bernoulli.MomentStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging a test on a symmetric border in the order core, column, diagonal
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

open Sum

theorem mean_border (f : Sample (Unit ⊕ I) → ℝ) :
    mean f = mean (fun B : Sample I => mean (fun x => mean (fun b => f (border B (pack b x))))) := by
  let g := fun (b : Bool) (p : Sample I × (I → Bool)) => f (border p.1 (pack b p.2))
  have he := mean_equiv (exposeBorder I).symm (f := fun x => g x.1 x.2) (g := f) (fun _ => rfl)
  rw [← he,mean_prod g]
  have hc (b : Bool) : mean (g b) = mean (fun B => mean (fun x => f (border B (pack b x)))) :=
    mean_prod (fun B x => f (border B (pack b x)))
  simp_rw [hc]
  rw [mean_comm]
  exact congrArg mean (funext fun B => mean_comm (fun b x => f (border B (pack b x))))

omit [DecidableEq I] [Fintype I] in
theorem intBits_border (B : Sample I) (x : I → Bool) (b : Bool) :
    intBits (border B (pack b x)) = augment (intBits B) (wordVec ℤ x) (pick 1 b) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem bit_step (B : Sample I) (he : Eligible (intBits B) M k) (hp : p.Prime) (j : ℕ) :
    mean (fun x => mean (fun b => moment p M j (intBits (border B (pack b x))))) ≤
      ((1+error k)*factor j)*moment p M (j+1) (intBits B) := by
  simpa only [intBits_border,add_zero] using moment_step he hp j 0 0

def trim (B : Sample (Fin (n+1))) := core (relabel (firstEquiv n) B)

theorem prob_trim (P : Sample (Fin n) → Prop) :
    prob (fun B => P (trim B)) = prob P := by
  refine Eq.trans ?_ (prob_fst (Ω' := Unit ⊕ Fin n → Bool) P)
  exact prob_equiv ((relabel (firstEquiv n)).trans (borderEquiv (Fin n))) fun _ => Iff.rfl

theorem moment_trim (P : Sample (Fin n) → Prop) (p M j : ℕ) :
    mean (fun B => ind (P (trim B)) * moment p M j (intBits B)) =
      mean (fun A => ind (P A) * mean (fun x =>
        mean (fun b => moment p M j (intBits (border A (pack b x)))))) := by
  let f := fun B : Sample (Unit ⊕ Fin n) => ind (P (core B)) * moment p M j (intBits B)
  refine Eq.trans (mean_equiv (relabel (firstEquiv n)) (g := f) ?_) ?_
  · intro B
    exact congrArg (ind (P (trim B)) * ·) (moment_relabel (firstEquiv n))
  rw [mean_border]
  simp only [f,core_border,mean_const_mul]

end Bernoulli.Frame
