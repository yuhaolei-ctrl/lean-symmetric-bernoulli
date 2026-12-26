module

public import Bernoulli.CompletionPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing all qualified columns in one lattice into a single admissible family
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
variable {o : Source n} {Z : Finset (Source n)}
variable {w₁ w₂ : Unit ⊕ Idx n → Bool}
variable {Y₀ : Finset (Row n)}

theorem build_start (hs : Sound (original A L)) (hk : Budget n K) (h1 : 0 < magnitude A)
    (h2 : magnitude A ≤ K*n) (h3 : first A ∈ F) (h4 : lastPoint A ∈ F)
    (h5 : ∀ P ∈ F, Valid (original A L) P ∧ Modest A K P) :
    Start A L K (magnitude A) F := by
  refine ⟨⟨⟨h1,h2,?_,?_⟩,h3,h4,size_ll _,size_rr _,size_lr _⟩,hk,hs⟩
  · intro P hp
    obtain ⟨h,g⟩ := h5 _ hp
    exact ⟨h,g.short,g.lower⟩
  intro P hp Q hq
  obtain ⟨h,g⟩ := h5 _ hp
  obtain ⟨h',g'⟩ := h5 _ hq
  exact residual_close hs h h' g.weight g'.weight

theorem qualified_card (ha : Pass H l u v A) (hl : Complete (intBits A) L) (hz : Zone n l u)
    (hk : Budget n K) (hy : ∀ w ∈ Y₀, Qualified K A w ∧ (candidate A w).z ∈ L) :
    #Y₀ ≤ capacity K (A,L) := by
  classical
  by_cases hn : Y₀.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have h := (hy w hw).1
    let V := Y₀.image (candidate A)
    let F := insert (first A) (insert (lastPoint A) V)
    have hs := original_sound ha hl
    have he : Start A L K (magnitude A) F := by
      refine build_start hs hk h.positive h.upper (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _)) ?_
      intro P hP
      rcases mem_insert.mp hP with rfl|hP'
      · exact ⟨first_valid hs,h.first⟩
      rcases mem_insert.mp hP' with rfl|hP''
      · exact ⟨last_valid hs,h.second⟩
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hP''
      obtain ⟨ht,hm⟩ := hy z hz'
      exact ⟨candidate_valid ht.fits hm,ht.extra⟩
    have hc : #Y₀ = #V := (card_image_of_injective _ (candidate_inj ha.inv)).symm
    exact (hc.le.trans (card_le_card (show V ⊆ F from
      fun _ hV => mem_insert_of_mem (mem_insert_of_mem hV)))).trans (he.capacity_ge ha hz)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  omega

abbrev PairRow (n : ℕ) := Sample (Idx n) × Row n

def RetainedPair (H : Columns n) (l u v : ℕ) (K : ℝ) (x : PairRow n) :=
  Pass H l u v x.1 ∧ Qualified K x.1 x.2

theorem witnessed (H : Columns n) (l u v : ℕ) (K : ℝ) :
    ∃ f : PairRow n → Source n, ∀ x, RetainedPair H l u v K x →
      (f x).1 = x.1 ∧ Active (f x) H l u v ∧ (candidate x.1 x.2).z ∈ (f x).2 := by
  classical
  have he (x : PairRow n) : ∃ L : Set (Vec n), RetainedPair H l u v K x →
      Complete (intBits x.1) L ∧ (candidate x.1 x.2).z ∈ L := by
    by_cases hx : RetainedPair H l u v K x
    · obtain ⟨L,hL⟩ := candidate_complete hx.2.fits
      exact ⟨L,fun _ => hL⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose g hg using he
  exact ⟨fun x => (x.1,g x),fun x hx => ⟨rfl,⟨hx.1,(hg x hx).1⟩,(hg x hx).2⟩⟩

end Bernoulli.Plane
