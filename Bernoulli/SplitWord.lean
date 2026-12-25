module

public import Bernoulli.Decouple
import Mathlib.Tactic.Positivity

/-!
# Two bit columns sharing their coordinates outside a fixed set
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι K : Type} [Field K]

def wordVec (K : Type) [Ring K] (x : ι → Bool) : ι → K := fun i => pick 1 (x i)

@[simp] theorem wordVec_apply {K : Type} [Ring K] (x : ι → Bool) (i : ι) :
    wordVec K x i = pick 1 (x i) := rfl

theorem wordVec_inj : Function.Injective (wordVec K (ι := ι)) := by
  intro x y h
  exact funext fun i => pick_injective (one_ne_zero : (1:K) ≠ 0) (congrFun h i)

theorem word_dot {K : Type} [Ring K] [Fintype ι] (v : ι → K) (x : ι → Bool) :
    wordVec K x ⬝ᵥ v = walk v univ x := by
  apply sum_congr rfl
  intro i _
  cases he : x i <;> simp [he]

variable [DecidableEq ι]

abbrev RestBits (S : Finset ι) := {i // i ∉ S} → Bool

def joinBits (S : Finset ι) : (RestBits S × (S → Bool)) ≃ (ι → Bool) :=
  (Equiv.prodComm _ _).trans (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).symm

theorem join_apply (S : Finset ι) (x : RestBits S) (u : S → Bool) (i : ι) :
    joinBits S (x,u) i = if h : i ∈ S then u ⟨i,h⟩ else x ⟨i,h⟩ := rfl

def wordDiff (K : Type) [Ring K] (S : Finset ι) (u v : S → Bool) : ι → K :=
  wordVec K (joinBits S (fun _ => false,u)) - wordVec K (joinBits S (fun _ => false,v))

theorem wordDiff_eq {K : Type} [Ring K] (S : Finset ι) (x : RestBits S) (u v : S → Bool) :
    wordVec K (joinBits S (x,u)) - wordVec K (joinBits S (x,v)) = wordDiff K S u v := by
  funext i
  by_cases h : i ∈ S <;> simp [wordDiff,join_apply,h]

theorem wordDiff_ne (S : Finset ι) {u v : S → Bool} (h : u ≠ v) :
    wordDiff K S u v ≠ 0 := by
  intro he
  exact h (congrArg Prod.snd ((joinBits S).injective
    (wordVec_inj (sub_eq_zero.mp he))))

variable [Fintype ι]

theorem atom_slice (S : Finset ι) (u : S → Bool) (v : ι → K) (a : K) :
    prob (fun x : RestBits S => wordVec K (joinBits S (x,u)) ⬝ᵥ v = a) ≤
      (2:ℝ)^#S * atom (walk v univ) a := by
  have he : (Nat.card (S → Bool) : ℝ) = 2^#S := by
    simp [Nat.card_eq_fintype_card]
  rw [← he]
  refine (prob_slice (fun x y => wordVec K (joinBits S (x,y)) ⬝ᵥ v = a) u).trans_eq ?_
  congr 1
  exact prob_equiv (joinBits S) fun p => by rw [word_dot]

theorem prob_split_word {Ω : Type} [Fintype Ω] (S : Finset ι)
    (P : Ω → (ι → Bool) → Prop) :
    prob (fun p : Ω × (ι → Bool) => P p.1 p.2) =
      prob (fun p : (Ω × RestBits S) × (S → Bool) => P p.1.1 (joinBits S (p.1.2,p.2))) := by
  symm
  let e := (Equiv.prodAssoc Ω (RestBits S) (S → Bool)).trans
    (Equiv.prodCongr (Equiv.refl Ω) (joinBits S))
  exact prob_equiv e (fun _ => Iff.rfl)

end Bernoulli
