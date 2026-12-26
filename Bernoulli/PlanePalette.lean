module

public import Bernoulli.PlaneScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic grid for the two coordinates of every possible reverse point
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

noncomputable def color (γ : Gauge X) (E P : Point n) : ℤ × ℤ :=
  (shade (γ.x E) (γ.x P),shade (γ.y E) (γ.y P))

def palette (l : ℕ) := box (210*l+1) ×ˢ box (210*l+1)

theorem palette_size (l : ℕ) : #(palette l) = (420*l+3)^2 := by
  rw [palette,card_product,card_box,sq]
  congr 1 <;> omega

theorem Gauge.positive (γ : Gauge X) (h : Clique X K S F) (hp : P ∈ F) :
    0 < γ.x P ∧ 0 < γ.y P := by
  have he := (abs_pos.mpr (h.normal hp)).trans_le (γ.self (h.node _ hp).toValid)
  exact ⟨pos_of_mul_pos_left he (γ.y0 _),pos_of_mul_pos_right he (γ.x0 _)⟩

theorem Gauge.x_le (γ : Gauge X) (h : Clique X K S F) (hp : P ∈ F) (hq : Q ∈ F) :
    γ.x P ≤ (4*K)*((n:ℝ)+1)^100*γ.x Q := by
  refine coordinate_le (γ.x0 _) (γ.positive h hq).1 h.positive
    ((h.node _ hq).lower.trans (mul_le_mul_of_nonneg_right (γ.self (h.node _ hq).toValid)
      (by positivity))) ?_
  exact γ.cross (h.node _ hp).toValid (h.node _ hq).toValid (h.close _ hp _ hp)
    (h.close _ hq _ hq) (h.close _ hp _ hq)

theorem Gauge.y_le (γ : Gauge X) (h : Clique X K S F) (hp : P ∈ F) (hq : Q ∈ F) :
    γ.y P ≤ (4*K)*((n:ℝ)+1)^100*γ.y Q := by
  have he := γ.self (h.node _ hq).toValid
  rw [mul_comm] at he
  refine coordinate_le (γ.y0 _) (γ.positive h hq).2 h.positive
    ((h.node _ hq).lower.trans (mul_le_mul_of_nonneg_right he (by positivity))) ?_
  rw [mul_comm]
  exact γ.cross (h.node _ hq).toValid (h.node _ hp).toValid (h.close _ hq _ hq)
    (h.close _ hp _ hp) (h.close _ hq _ hp)

theorem Gauge.colored (γ : Gauge X) (w : Window n l u) (hk : Budget n K) (h : Clique X K S F)
    (he : E ∈ F) (hp : P ∈ F) : color γ E P ∈ palette l :=
  mem_product.mpr
    ⟨shade_mem w hk (γ.positive h he).1 (γ.positive h hp).1 (γ.x_le h he hp) (γ.x_le h hp he),
      shade_mem w hk (γ.positive h he).2 (γ.positive h hp).2 (γ.y_le h he hp) (γ.y_le h hp he)⟩

end Bernoulli.Plane
