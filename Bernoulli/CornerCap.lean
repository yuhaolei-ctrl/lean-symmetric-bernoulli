module

public import Bernoulli.MassCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal extensions for a two-coordinate border with a fixed corner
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
open ZoneBounds
variable {i j : ℕ}
set_option exponentiation.threshold 3000
variable [Fintype J] [DecidableEq J] {L : Set (I → ℝ)} {C : Mat I} {p P M : ℕ}
variable {Λ : Type} [Fintype Λ] {X : Ω → Mat I} {Y : Λ → Mat J}
variable {F G : ℝ} {R : Ω → Prop}

abbrev Base (I : Type) := Sample I × (I → Bool) × (I → Bool)

def corner (f : Bool) (a : ℤ) (g : Bool) (w : Base I) :=
  block w.1 w.2.1 w.2.2 (pick 1 f) a (pick 1 g)

def inserted (f g : Bool) (w : Base I) := doubleSample w.1 w.2.1 w.2.2 f false g

omit [Fintype I] [DecidableEq I] in
theorem insert_corner (f : Bool) (a : ℤ) (g : Bool) (w : Base I) :
    framed (Reverse.attach a 0) 0 (inserted f g w) = corner f a g w := by
  rw [inserted,doubleSample,framed_border,lower_at,add_zero]
  have he : intCol (pack false w.2.2) + Reverse.attach a 0 = Reverse.attach a (intCol w.2.2) := by
    funext i
    rcases i with _|i
    · exact zero_add a
    exact add_zero _
  rw [he]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem relabel_border (e : J ≃ I) (B : Sample (Unit ⊕ I)) (c : I → ℤ) (d : ℤ) :
    let i := Equiv.sumCongr (Equiv.refl Unit) e
    (framed c d B).submatrix i i = framed (c ∘ e) d (relabel i B) := by
  ext (i|i) (j|j) <;> rfl

theorem base_mean (h : Base I → ℝ) :
    mean h = mean (fun D => mean (fun r => mean (fun s => h (D,r,s)))) := by
  rw [mean_prod (fun D p => h (D,p))]
  exact congrArg mean (funext fun D => mean_prod (fun r s => h (D,r,s)))

theorem cost_base (H : Columns n) :
    cost H = prob (fun w : Base (Fin n) => H w.1 w.2.1 w.2.2) := by
  rw [prob_eq_mean,base_mean]
  simp only [cost,prob_eq_mean]

theorem corner_cap (hz : Zone (n+1) l u) (f : Bool) (a : ℤ) (g : Bool) :
    ∃ R, Cap (limit (n+1) u) (8*exp (-band (n+1) u 34)) (8*(144*exp 17))
      (corner (I := Fin n) f a g) R := by
  let e := (firstEquiv n).symm
  let i := Equiv.sumCongr (Equiv.refl Unit) e
  let c : Unit ⊕ Fin n → ℤ := Reverse.attach a 0
  obtain ⟨R,hR⟩ := cap_shift hz (c ∘ e) 0
  refine ⟨_,hR.transfer i (fun w => relabel i (inserted f g w)) ?_ (by norm_num) ?_⟩
  · intro h hh
    rw [base_mean]
    refine (double_mean (h ∘ relabel i) (fun _ => hh _) f false g).trans_eq ?_
    exact congrArg (8 * ·) (mean_equiv (relabel i) (fun _ => rfl))
  · intro w
    rw [← insert_corner]
    exact relabel_border e _ _ _

end Bernoulli.Exchange
