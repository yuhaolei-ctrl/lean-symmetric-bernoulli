module

public import Bernoulli.TesterSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A maximal family separated modulo bounded errors
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}
variable {p : ℤ} {S : Finset (Fin n)}

def Allowed (U : Parity.Grid (Fin n)) (l : ℕ) (x : Fin n → ℤ) :=
  x ∈ U ∧ ∀ j, |x j| ≤ ((2*err n l:ℕ):ℤ)

def Apart (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ) (p : ℤ)
    (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S.powerset, ∀ b ∈ S.powerset, ∀ x, Allowed U l x →
    p • ((∑ i ∈ a, v i) - ∑ i ∈ b, v i) = pairing v x → a = b

def Expressed (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ) (p : ℤ)
    (S : Finset (Fin n)) (i : Fin n) : Prop :=
  ∃ a ⊆ S, ∃ b ⊆ S, ∃ x, Allowed U l x ∧
    p • v i = p • ((∑ j ∈ a, v j) - ∑ j ∈ b, v j) + pairing v x

omit [NeZero q] in
theorem apart_empty (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ) (p : ℤ) :
    Apart v U l p ∅ := by simp [Apart]

omit [NeZero q] in
theorem apart_sub {T : Finset (Fin n)} (h : Apart v U l p S) (ht : T ⊆ S) :
    Apart v U l p T :=
  fun a ha b hb => h a (powerset_mono.mpr ht ha) b (powerset_mono.mpr ht hb)

omit [NeZero q] in
theorem apart_insert (h : Apart v U l p S) {i : Fin n} (hi : i ∉ S)
    (he : ¬Expressed v U l p S i) : Apart v U l p (insert i S) := by
  intro a ha b hb x hx hy
  rw [powerset_insert] at ha hb
  have hn (t) (ht : t ∈ S.powerset) : i ∉ t := fun hi' => hi (mem_powerset.mp ht hi')
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact h a ha b hb x hx hy
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    rw [sum_insert (hn _ hc),smul_sub,smul_add] at hy
    have hg : Allowed U l (-x) := ⟨U.neg_mem hx.1,fun j => by simpa using hx.2 j⟩
    exfalso
    refine he ⟨a,mem_powerset.mp ha,c,mem_powerset.mp hc,-x,hg,?_⟩
    rw [map_neg,← hy,smul_sub]
    abel
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    rw [sum_insert (hn _ hc),smul_sub,smul_add] at hy
    exfalso
    refine he ⟨b,mem_powerset.mp hb,c,mem_powerset.mp hc,x,hx,?_⟩
    rw [← hy,smul_sub]
    abel
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    rw [sum_insert (hn _ hc),sum_insert (hn _ hd),add_sub_add_left_eq_sub] at hy
    rw [h c hc d hd x hx hy]

omit [NeZero q] in
theorem maximal_apart (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ) (p : ℤ) :
    ∃ S, Apart v U l p S ∧ ∀ i, Expressed v U l p S i := by
  classical
  let T := univ.filter (Apart v U l p)
  obtain ⟨S,hS,hm⟩ := exists_max_image T card ⟨∅,mem_filter.mpr
    ⟨mem_univ _,apart_empty _ _ _ _⟩⟩
  have hs := (mem_filter.mp hS).2
  refine ⟨S,hs,?_⟩
  intro i
  by_cases hi : i ∈ S
  · exact ⟨{i},singleton_subset_iff.mpr hi,∅,empty_subset _,0,⟨U.zero_mem,by simp⟩,by simp⟩
  by_contra he
  have hh := hm (insert i S) (mem_filter.mpr ⟨mem_univ _,apart_insert hs hi he⟩)
  rw [card_insert_of_notMem hi] at hh
  omega

end Bernoulli.Cube
