module

public import Bernoulli.DirectionForcing
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many choices of the first new point have a matching partner
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}
variable {U V' : MapR n}
variable {γ : Gauge X} {α β ε δ : ℝ} {M : ℕ}
variable {ζ : ℤ × ℤ}
variable {b₀ : Bool}
variable {r s : Trip n} {B : Label} {w : Base (Fin n)} {Zs : Finset (Trip n)}
open Bernoulli.Profile
variable {L₀ : Form n} {T₀ : MapR n} {a₁ a₂ : Idx n → ℤ}
variable {d₀ : ℕ}

structure Selection (d p : ℕ) : Prop where
  pos : 0 < p
  kind : p = 1 ∨ p.Prime
  small : p ≤ d
  enough : d ≤ 8*p
  space : p ≠ 1 → 4*p ≤ d

theorem select_prime (hd : 0 < d₀) : ∃ p, Selection d₀ p := by
  by_cases h : d₀ ≤ 8
  · exact ⟨1,by decide,Or.inl rfl,hd,h,fun hn => (hn rfl).elim⟩
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (d₀/8) (by omega)
  exact ⟨p,hp.pos,Or.inr hp,by omega,by omega,fun _ => by omega⟩

theorem force_many {ι κ : Type} [Fintype κ] (s : Finset ι) (u : ι) (f : ι → κ)
    (h : Fintype.card κ + 1 + p ≤ #s) :
    ∃ V : Finset ι, p ≤ #V ∧ ∀ x ∈ V, x ∈ s ∧ u ≠ x ∧ ∃ y ∈ s, x ≠ y ∧ f x = f y := by
  classical
  let good (x : ι) := ∃ y ∈ s, x ≠ y ∧ f x = f y
  let A := s.filter good
  let B := s.filter fun x => ¬good x
  have hinj : Set.InjOn f B := by
    intro x hx y hy he
    exact not_not.mp fun hn => (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,hn,he⟩
  have hc : #B ≤ Fintype.card κ := (card_image_of_injOn hinj).symm.le.trans (card_le_univ _)
  have he : #A + #B = #s := card_filter_add_card_filter_not good
  refine ⟨A.erase u,?_,?_⟩
  · have hu := card_le_card_sdiff_add_card (s := A) (t := {u})
    simp only [sdiff_singleton_eq_erase,card_singleton] at hu
    omega
  intro x hx
  obtain ⟨hn,hx'⟩ := mem_erase.mp hx
  exact ⟨(mem_filter.mp hx').1,Ne.symm hn,(mem_filter.mp hx').2⟩

theorem units_ne (A : Sample (Idx n)) : first A ≠ lastPoint A := by
  intro he
  have ht : (left : Idx n) = right := axis_injective (congrArg Point.z he)
  cases ht

theorem Start.marked (h : Start A L K S F) (hp : Selection d₀ p) (hs : d₀ ≤ #F) :
    ∃ V : Finset (Point n), p ≤ #V ∧ ∀ P ∈ V, P ∈ F ∧ first A ≠ P ∧
      ∃ Q ∈ F, P ≠ Q ∧ (p = 1 ∨ Flag p (rebase (original A L) P Q).L) := by
  classical
  rcases hp.kind with rfl|hm
  · refine ⟨{lastPoint A},by simp,?_⟩
    intro P hP
    obtain rfl := mem_singleton.mp hP
    exact ⟨h.second,units_ne A,_,h.first,Ne.symm (units_ne A),Or.inl rfl⟩
  have : Fact p.Prime := ⟨hm⟩
  obtain ⟨f,hf⟩ := partition_mark (p := p) h.sound
  have he : Fintype.card (Option (ZMod p)) + 1 + p ≤ #F := by
    rw [Fintype.card_option,ZMod.card]
    have := hp.space hm.ne_one
    have := hm.two_le
    omega
  obtain ⟨V,hV,hg⟩ := force_many F (first A) f he
  refine ⟨V,hV,fun P hP => ?_⟩
  obtain ⟨h1,h2,Q,h3,h4,h5⟩ := hg P hP
  exact ⟨h1,h2,Q,h3,h4,Or.inr (hf P Q (h.node _ h1).toValid (h.node _ h3).toValid h5)⟩

end Bernoulli.Plane
