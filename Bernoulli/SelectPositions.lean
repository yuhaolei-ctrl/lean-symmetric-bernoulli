module

public import Bernoulli.ReadyLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relabelling any ordered triple of distinct positions
-/

@[expose] public section

namespace Bernoulli.Transfer

open Finset

open Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {m n l u v t : ℕ} {B : Sample I} {x : I → Bool} {w : Unit ⊕ I → Bool}
open Profile Profile.Edge Filter
variable {E : Sample (Fin n) → Prop}
open Bernoulli.Frame Exchange
set_option exponentiation.threshold 3000
open Plane
variable {K : ℝ}
open scoped Topology
variable {c : ℝ}

omit [DecidableEq J] [Fintype I] [Fintype J] in
def place (e : J ≃ I) (a : J) (i : I) : J ≃ I :=
  e.trans (Equiv.swap (e a) i)

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem place_here (e : J ≃ I) (a : J) (i : I) : place e a i a = i :=
  Equiv.swap_apply_left _ _

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem place_there (e : J ≃ I) {a b : J} {i j : I}
    (hb : b ≠ a) (he : e b = j) (hj : j ≠ i) : place e a i b = j := by
  rw [place,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (e.injective.ne hb) (he ▸ hj)]
  exact he

abbrev Pos (n : ℕ) := Fin (n+3)

def initial (n : ℕ) : Triple n ≃ Pos n :=
  (Equiv.sumCongr (Equiv.refl Unit) (twiceEquiv n)).trans (firstEquiv (n+2))

def select (k i j : Pos n) : Triple n ≃ Pos n :=
  place (place (place (initial n) (inl ()) k) (inr left) i) (inr right) j

variable {k i j : Pos n}

theorem select_pivot (hi : k ≠ i) (hj : k ≠ j) : select k i j (inl ()) = k :=
  place_there _ (by simp) (place_there _ (by simp) (place_here _ _ _) hi) hj

theorem select_left (h : i ≠ j) : select k i j (inr left) = i :=
  place_there _ (by simp [left,right]) (place_here _ _ _) h

theorem select_right (k i j : Pos n) : select k i j (inr right) = j := place_here _ _ _

def Works (K : ℝ) (A : Sample (Pos n)) (k i j : Pos n) :=
  Ready K (relabel (select k i j) A)

noncomputable def score (K : ℝ) (A : Sample (Pos n)) :=
  ∑ k, ∑ i, ∑ j, ind (Works K A k i j)

theorem score_nonneg (K : ℝ) (A : Sample (Pos n)) : 0 ≤ score K A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _

end Bernoulli.Transfer
