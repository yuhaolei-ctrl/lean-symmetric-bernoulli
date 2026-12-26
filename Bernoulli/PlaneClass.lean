module

public import Bernoulli.PlaneNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Returning one entire color class to a common original family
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

theorem Possible.reuse (h : Possible X K W M P)
    (hS : S ≤ |remnant X P P| * ((n:ℝ)+1)^100) : Member X K S P := by
  obtain ⟨_,_,_,hf,_,_⟩ := h
  have hp := hf.node _ hf.first
  exact ⟨hp.toValid,hp.short,hS⟩

theorem Based.expand (h : Based X K S E G F) (hs : Sound X) (hk : Budget n K)
    (mem : ∀ P ∈ V, Member X K S P)
    (near : ∀ P ∈ V, ∃ Q, (Q = E ∨ Q = G) ∧ Near γ P Q)
    (he : E ∈ V) (hg : G ∈ V) : Based X K S E G V := by
  refine ⟨⟨h.positive,h.upper,mem,?_⟩,he,hg,h.ll,h.rr,h.lr⟩
  intro P hp R hr
  obtain ⟨a,ha,hpa⟩ := near _ hp
  obtain ⟨b,hb,hrb⟩ := near _ hr
  have hv {Q : Point n} (hq : Q = E ∨ Q = G) : Valid X Q := by
    rcases hq with rfl|rfl
    · exact (h.node _ h.first).toValid
    exact (h.node _ h.second).toValid
  exact near_bound hs hk h.positive (hv ha) (hv hb) (mem _ hp).toValid (mem _ hr).toValid
    (h.bounds hs ha ha) (h.bounds hs hb hb) (h.bounds hs ha hb) hpa hrb

theorem one_class (hs : Sound X) (hk : Budget n K)
    (hv : ∀ P ∈ V, Possible X K W M P) (hc : ∀ P ∈ V, color γ W P = ζ) :
    #V ≤ M := by
  classical
  by_cases hh : V.Nonempty
  · obtain ⟨E,he,hmin⟩ := V.exists_min_image (fun P => |remnant X P P|) hh
    obtain ⟨G,S,F,h,_,hl⟩ := hv _ he
    have hm (P) (hp : P ∈ V) : Member X K S P :=
      (hv _ hp).reuse ((h.node _ h.first).lower.trans
        (mul_le_mul_of_nonneg_right (hmin P hp) (by positivity)))
    refine (card_le_card (subset_insert G V)).trans (hl S _ (h.expand (γ := γ)
      hs hk ?_ ?_ (mem_insert_of_mem he) (mem_insert_self _ _)))
    · intro P hp
      rcases mem_insert.mp hp with rfl|hP
      · exact h.node _ h.second
      exact hm _ hP
    intro P hp
    rcases mem_insert.mp hp with rfl|hP
    · exact ⟨_,Or.inr rfl,near_refl γ _⟩
    exact ⟨E,Or.inl rfl,near_color ((hc P hP).trans (hc E he).symm)
      ((hv _ hP).positive γ) ((hv _ he).positive γ)⟩
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
  omega

theorem possible_bound (hs : Sound X) (hk : Budget n K) (w : Window n l u) (γ : Gauge X)
    (hv : ∀ P ∈ V, Possible X K W M P) : #V ≤ (420*l+3)^2 * M := by
  have he : Set.MapsTo (color γ W) V (palette l) := by
    intro P hp
    obtain ⟨G,S,F,h,hw,_⟩ := hv P hp
    exact γ.colored w hk h.toClique hw h.first
  rw [card_eq_sum_card_fiberwise he,← palette_size]
  refine (sum_le_sum (fun ζ _ => one_class (γ := γ) (W := W) (ζ := ζ) hs hk
    (V := V.filter (fun P => color γ W P = ζ)) (fun _ hp => hv _ (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2))).trans_eq ?_
  simp

end Bernoulli.Plane
