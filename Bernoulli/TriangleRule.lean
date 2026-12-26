module

public import Bernoulli.CapEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale-invariant test on three table entries and two adjugate combinations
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
variable {Δ : ℝ}

def Tall (A : Sample (Pos n)) (u : Full n) (R : ℝ) (i j : Pos n) :=
  R ≤ sizeR n ^ 10 * |edge A u i j|

structure Table (A : Sample (Pos n)) (u : Full n) (K R : ℝ) : Prop where
  pos : 0 < R
  bound : ∀ i j, Regular K u i → Regular K u j → |edge A u i j| ≤ R

structure Strong (A : Sample (Pos n)) (u : Full n) (K : ℝ) (k i j : Pos n) : Prop where
  det : det2 A u k i j ≠ 0
  fst : rms (arm A u k i j) ≤ K^200 * |det2 A u k i j|
  snd : rms (arm A u k j i) ≤ K^200 * |det2 A u k i j|

structure Triangle (A : Sample (Pos n)) (u : Full n) (K R : ℝ) (k i j : Pos n) : Prop where
  hk : Regular K u k
  hi : Regular K u i
  hj : Regular K u j
  ki : Tall A u R k i
  kj : Tall A u R k j
  ij : Tall A u R i j

theorem Tall.ne (h : Tall A u R i j) (hr : 0 < R) : i ≠ j := by
  rintro rfl
  rw [Tall,edge_self,abs_zero,mul_zero] at h
  exact hr.not_ge h

theorem Data.tall_swap (H : Data A u) (hi : u i ≠ 0) (hj : u j ≠ 0)
    (h : Tall A u R i j) : Tall A u R j i := by
  rwa [Tall,H.edge_symm hi hj]

theorem Triangle.corners (h : Triangle A u K R k i j) (H : Data A u)
    (hK : 0 < K) (hr : 0 < R) (hs : Strong A u K k i j) : Corners A u k i j :=
  ⟨H,h.hk.ne hK,h.hi.ne hK,h.hj.ne hK,h.ki.ne hr,h.kj.ne hr,h.ij.ne hr,hs.det⟩

theorem Triangle.link_bound (h : Triangle A u K R k i j) (H : Data A u)
    (hK : 0 < K) (ht : Table A u K R) : |link A u k i j| ≤ 2*R := by
  have he := H.edge_eq (h.hk.ne hK) (h.hi.ne hK) (h.hj.ne hK)
  have ha := abs_le.mp (ht.bound k i h.hk h.hi)
  have hb := abs_le.mp (ht.bound k j h.hk h.hj)
  have hc := abs_le.mp (ht.bound i j h.hi h.hj)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,he,ht.pos]

theorem Triangle.swap (h : Triangle A u K R k i j) (H : Data A u)
    (hK : 0 < K) : Triangle A u K R k j i :=
  ⟨h.hk,h.hj,h.hi,h.kj,h.ki,H.tall_swap (h.hi.ne hK) (h.hj.ne hK) h.ij⟩

theorem Strong.swap (hs : Strong A u K k i j) (h : Corners A u k i j) :
    Strong A u K k j i := by
  refine ⟨h.swap.det,?_,?_⟩
  · rw [h.det_swap h.hk h.hi h.hj]; exact hs.snd
  rw [h.det_swap h.hk h.hi h.hj]; exact hs.fst

end Bernoulli.Pole
