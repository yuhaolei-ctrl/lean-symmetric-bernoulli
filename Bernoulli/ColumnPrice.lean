module

public import Bernoulli.ReverseCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilities for an independent reverse column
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

noncomputable def expense (n u : ℕ) := exp (3*band n u 1)

theorem probability {P : (Fin n → Bool) → Prop}
    (h : ∀ {J : Type} [Finite J] [Nonempty J] {x : J → Fin n → Bool},
      Function.Injective x → (∀ i, P (x i)) → totalLog J ≤ 3 * band n u 1) :
    prob P ≤ expense n u / 2^n := by
  by_cases hp : Nonempty (Subtype P)
  · have he := h (J := Subtype P) Subtype.val_injective Subtype.property
    have hh : (Nat.card (Subtype P):ℝ) ≤ expense n u :=
      (log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp he
    rw [prob,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Fin n),Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right hh (by positivity)
  rw [prob_of_empty (fun x hx => hp ⟨⟨x,hx⟩⟩)]
  unfold expense
  positivity

theorem first_price (hz : Zone n l u) (hb : Cloud u l B)
    (he : C = augment (intBits B) p d) (hc : datum n u C) (a : ℤ) :
    prob (FirstChoice B C a) ≤ expense n u / 2^n :=
  probability fun hi hx => first_choice hz hb he hc hi hx

theorem second_price (hz : Zone n l u) (hb : Cloud u l B)
    (he : C = augment (intBits B) p d) (hc : datum n u C)
    (he' : E = augment C w' e) (hinv : E.det ≠ 0) (a b : ℤ) :
    prob (SecondChoice B C E a b) ≤ expense n u / 2^n :=
  probability fun hi hx => second_choice hz hb he hc he' hinv hi hx

end Bernoulli.Reverse
