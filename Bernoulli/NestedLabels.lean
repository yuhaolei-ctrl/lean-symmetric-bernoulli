module

public import Bernoulli.RankOneLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composing labels whose definitions depend on the fiber
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real

variable {r s t x y z a b c : ℝ} {d D g : ℕ} {m k u v i j : ℤ}
variable {J : Type}

abbrev Piece {X : Type} (f : J → X) (o : Set.range f) := {i // f i = o.val}

instance {X : Type} (f : J → X) (o : Set.range f) : Nonempty (Piece f o) :=
  let ⟨i,hi⟩ := o.property
  ⟨⟨i,hi⟩⟩

theorem nested {X Y : Type} (f : J → X) {P : J → J → Prop}
    (h : ∀ o, ∃ g : Piece f o → Y, ∀ i j, g i = g j → P i.val j.val) :
    ∃ g : J → X × Y, ∀ i j, g i = g j → P i j := by
  choose g hg using h
  let r := Set.rangeFactorization f
  let part (i) : Piece f (r i) := ⟨i,rfl⟩
  let l (i) := g (r i) (part i)
  have he (i) (o : Set.range f) (hi : f i = o.val) : l i = g o ⟨i,hi⟩ := by
    have ht : r i = o := Subtype.ext hi
    subst o
    rfl
  refine ⟨fun i => (f i,l i),fun i j hij => ?_⟩
  obtain ⟨hf,hl⟩ := Prod.mk.inj hij
  exact hg (r i) (part i) ⟨j,hf.symm⟩ (hl.trans (he j (r i) hf.symm))

theorem two_denominators {f h : J → ℤ} (hD : D ≠ 0) (ha : Whole ((D:ℝ)*a))
    (hs : ∀ i, Whole (axis a f i i + axis b h i i)) :
    ∃ L : J → D.divisors × D.divisors, ∀ i j, L i = L j →
      Whole (2 * (axis a f i j + axis b h i j)) := by
  have hh (i) : den (axis a f i i) ∈ D.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨den_nat.mp ?_,hD⟩
    convert ha.scale (f i*f i) using 1
    rw [axis,Int.cast_mul]
    ring
  let F (i) : D.divisors := ⟨_,hh i⟩
  apply nested F
  intro o
  exact single_denominator (f := fun i : Piece F o => f i) (h := fun i => h i)
    o.val.property (fun i => congrArg Subtype.val i.property) (fun i => hs i)

end Bernoulli.Reverse
