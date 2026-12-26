module

public import Bernoulli.RmsGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating three exposed positions from the ordinary block
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
open Bernoulli.Exchange Bernoulli.Frame
variable {e : Transfer.Triple n ≃ Pos n} {p t₀ : Pos n} {b₀ : Fin n → ℝ}
set_option maxHeartbeats 500000

def head (e : Transfer.Triple n ≃ Pos n) := e (inl ())
def lef (e : Transfer.Triple n ≃ Pos n) := e (inr left)
def rig (e : Transfer.Triple n ≃ Pos n) := e (inr right)
def ord (e : Transfer.Triple n ≃ Pos n) (i : Fin n) := e (inr (ordinary i))
def down (e : Transfer.Triple n ≃ Pos n) (x : Full n) (i : Fin n) := x (ord e i)
def frame (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) := core (relabel e A)
def base (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) := (baseData (frame A e)).1
def leafAt (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) (p : Pos n) (i : Fin n) :=
  A s(p,ord e i)

theorem parts (e : Transfer.Triple n ≃ Pos n) (f : Pos n → ℝ) :
    ∑ i, f i = f (head e) + (f (rig e) + (f (lef e) + ∑ i, f (ord e i))) := by
  rw [← e.sum_comp f,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_sum_type,
    Fintype.sum_unique,Fintype.sum_sum_type,Fintype.sum_unique]
  rfl

theorem cases_three (e : Transfer.Triple n ≃ Pos n) (p : Pos n) :
    p = head e ∨ p = rig e ∨ p = lef e ∨ ∃ i, p = ord e i := by
  obtain ⟨p,rfl⟩ := e.surjective p
  rcases p with ⟨⟨⟩⟩|⟨⟨⟩⟩|⟨⟨⟩⟩|i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))

theorem dot_parts (e : Transfer.Triple n ≃ Pos n) (x y : Full n) :
    x ⬝ᵥ y = x (head e)*y (head e) + (x (rig e)*y (rig e) +
      (x (lef e)*y (lef e) + down e x ⬝ᵥ down e y)) :=
  parts e (fun i => x i * y i)

theorem down_le (e : Transfer.Triple n ≃ Pos n) (x : Full n) : energy (down e x) ≤ energy x := by
  have he := parts e (fun i => (x i)^2)
  change energy x = _ + (_ + (_ + energy (down e x))) at he
  linarith only [he,sq_nonneg (x (head e)),sq_nonneg (x (rig e)),sq_nonneg (x (lef e))]

theorem bits_parts (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) (x : Full n) (p : Pos n) :
    (bits A *ᵥ x) p = bits A p (head e)*x (head e) + (bits A p (rig e)*x (rig e) +
      (bits A p (lef e)*x (lef e) + colVec (leafAt A e p) ⬝ᵥ down e x)) :=
  dot_parts e (bits A p) x

theorem bits_down (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) (x : Full n) (i : Fin n) :
    down e (bits A *ᵥ x) i = colVec (leafAt A e (head e)) i * x (head e) +
      (colVec (leafAt A e (rig e)) i * x (rig e) +
      (colVec (leafAt A e (lef e)) i * x (lef e) + (bits (base A e) *ᵥ down e x) i)) := by
  rw [down,bits_parts A e,bits_symm A (ord e i) (head e),bits_symm A (ord e i) (rig e),
    bits_symm A (ord e i) (lef e)]
  rfl

end Bernoulli.Pole
