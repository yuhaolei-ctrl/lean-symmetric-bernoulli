module

public import Bernoulli.PerturbedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform partition with integral mixed differences
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

open Module Submodule
variable {X : J → Bool → ℤ} {M : ℕ} {H : Matrix J J ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {p q w : I → ℤ} {Y : J → I → ℤ} {Z : J → ℤ}

abbrev Code (A : Mat I) (g : ℕ) := (Fin g × First A) × Fin ((2*g^2)^2)

def Rectangles {T : Type} (f : J → T) (H : Matrix J J ℝ) : Prop :=
  ∀ i j k l, f i = f j → f i = f k → f i = f l → Whole (mixed H i j k l)

theorem assemble {U V : Type} (f : J → U)
    (h : ∀ o, ∃ l : Piece f o → V, ∀ i k, l i = l k → ∀ j r : Piece f o,
      Whole (mixed H i.val j.val k.val r.val)) :
    ∃ e : J → U × V, Rectangles e H := by
  choose g hg using h
  let r := Set.rangeFactorization f
  let part (i) : Piece f (r i) := ⟨i,rfl⟩
  let l (i) := g (r i) (part i)
  have he (i) (o : Set.range f) (hi : f i = o.val) : l i = g o ⟨i,hi⟩ := by
    have ht : r i = o := Subtype.ext hi
    subst o
    rfl
  refine ⟨fun i => (f i,l i),fun i j k t hij hik hit => ?_⟩
  obtain ⟨hf,hl⟩ := Prod.mk.inj hik
  exact hg (r i) (part i) ⟨k,hf.symm⟩ (hl.trans (he k (r i) hf.symm))
    ⟨j,(Prod.mk.inj hij).1.symm⟩ ⟨t,(Prod.mk.inj hit).1.symm⟩

theorem integral_rectangles (hs : Aᵀ = A) (ha : A.det ≠ 0) (L : Labels A g)
    (hh : ∀ i, Whole (corrected A Y Z b i i)) :
    ∃ e : J → Code A g, Rectangles e (corrected A Y Z b) := by
  obtain ⟨f,hf⟩ := corrected_labels hs ha L hh
  let F (i : J) := (L.label (Y i),f i)
  apply assemble F
  intro o
  have he (i j : Piece F o) : F i = F j := i.property.trans j.property.symm
  exact corrected_code (Y := fun i : Piece F o => Y i) (Z := fun i => Z i) (b := b) hs ha L
    (fun i j => congrArg Prod.fst (he i j)) (fun i j => hf i j (congrArg Prod.snd (he i j)))

theorem code_card (A : Mat I) (g : ℕ) :
    Fintype.card (Code A g) = 4*g^5*(#A.det.natAbs.divisors)^2 := by
  simp only [Code,First,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  ring

variable {n l u' : ℕ}

theorem code_cost (wz : Zone n l u') (hg : g ≤ limit n u')
    (hd : #A.det.natAbs.divisors ≤ 2^slots n u' 3) :
    Fintype.card (Code A g) ≤ 2^slots n u' 2 := by
  have he : g ≤ 2^slots n u' 3 :=
    hg.trans (Nat.pow_le_pow_right (by decide) (slots_anti (by decide)))
  rw [code_card]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
    (Nat.pow_le_pow_left hd _)).trans ?_
  rw [show 4=(2:ℕ)^2 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := wz.room (i := 3) (by decide)
  have h2 := wz.tiny
  have h3 := (Nat.mul_le_mul_left _ (by omega : 10 ≤ 2^u')).trans (slots_gap n u' 2)
  change slots n u' 3 * 10 ≤ slots n u' 2 at h3
  omega

end Bernoulli.Reverse
