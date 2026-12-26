module

public import Bernoulli.ReverseBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counts for reverse columns with fixed special data
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}
variable {w : Unit ⊕ I → ℤ} {a : ℤ} {x y : I → ℤ}

variable {U : J → Unit ⊕ I → ℤ} {V : J → I → ℤ} {s : J → Fin n → Bool}
variable {B : Sample (Fin n)} {C : Mat (Unit ⊕ Fin n)} {E : Mat (Unit ⊕ Unit ⊕ Fin n)}
variable {p q : Fin n → ℤ} {b c e : ℤ} {w' : Unit ⊕ Fin n → ℤ}

def CloseSelf (n : ℕ) (A : Mat I) (D : Mat (Unit ⊕ I)) (x : Unit ⊕ I → ℤ) :=
  |pair D x x - pair A (rest x) (rest x)| ≤ (radius n:ℝ)^2

noncomputable def selfOne (C : Mat (Unit ⊕ Fin n)) (a : ℤ) (x : Fin n → Bool) :=
  pair C (attach a (intCol x)) (attach a (intCol x))

def FirstChoice (B : Sample (Fin n)) (C : Mat (Unit ⊕ Fin n)) (a : ℤ) (x : Fin n → Bool) :=
  energy (solveCol B x) ≤ (n:ℝ)^2 ∧
  CloseSelf n (intBits B) C (attach a (intCol x)) ∧ Whole (selfOne C a x)

def SecondChoice (B : Sample (Fin n)) (C : Mat (Unit ⊕ Fin n)) (E : Mat (Unit ⊕ Unit ⊕ Fin n))
    (a b : ℤ) (x : Fin n → Bool) :=
  let y := attach a (intCol x)
  let z := attach b y
  energy (solveCol B x) ≤ (n:ℝ)^2 ∧ CloseSelf n (intBits B) C y ∧
    CloseSelf n C E z ∧ Whole (pair E z z)

variable [Finite J] [Nonempty J]

theorem first_choice (hz : Zone n l u) (hb : Cloud u l B)
    (he : C = augment (intBits B) p d) (hc : datum n u C)
    (hi : Function.Injective s) (hx : ∀ i, FirstChoice B C a (s i)) :
    totalLog J ≤ 3 * band n u 1 := by
  subst C
  obtain ⟨hs,hc,hd,g,hg,⟨L⟩⟩ := hc
  have ha := int_det_ne hb.1
  let X := fun i => attach a (intCol (s i))
  have hr := one_correction ha hc
  rw [inner_bits] at hr
  have h1 := gram_step (U := X) (m := radius n) (intBits_symmetric B) ha hc
    (fun i => (hx i).2.1)
  refine gram_cost hz hb hi (fun i => (hx i).1) hg hd hr ?_ h1 (trivial_bin _ _)
    (uncorrected hs hc L (fun i => (hx i).2.2))
  intro i j k
  rw [gram,pair_mixed]
  exact one_patch _ _ _ _ _

theorem second_choice (hz : Zone n l u) (hb : Cloud u l B)
    (he : C = augment (intBits B) p d) (hc : datum n u C)
    (he' : E = augment C w' e) (hinv : E.det ≠ 0)
    (hi : Function.Injective s) (hx : ∀ i, SecondChoice B C E a b (s i)) :
    totalLog J ≤ 3 * band n u 1 := by
  subst E C
  obtain ⟨hs,hc,hd,g,hg,⟨L⟩⟩ := hc
  have ha := int_det_ne hb.1
  let X := fun i => attach a (intCol (s i))
  let Y := fun i => attach b (X i)
  have hr := two_correction ha hinv
  rw [inner_bits] at hr
  have h1 := gram_step (U := Y) (m := radius n) hs hc hinv (fun i => (hx i).2.2.1)
  have h2 := gram_step (U := X) (m := radius n) (intBits_symmetric B) ha hc
    (fun i => (hx i).2.1)
  refine gram_cost hz hb hi (fun i => (hx i).1) hg hd hr ?_ h1 h2
    (corrected_gram hs hc hinv L (fun i => (hx i).2.2.2))
  intro i j k
  rw [gram,pair_mixed]
  exact two_patch _ _ _ _ _ _

end Bernoulli.Reverse
