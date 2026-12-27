module

public import Bernoulli.PeakColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two small incident edges force a large opposite edge at typical pairs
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
variable {H : Family A u K τ} {ht : Table A u K R}
set_option maxHeartbeats 500000

theorem Range.spare_eight (hR : Range n K τ) : 8 * K^8 * sizeR n ^ 2 ≤ sizeR n ^ 10 := by
  have h1 : 1 ≤ sizeR n := by rw [sizeR]; linarith only [hR.n100]
  have he : 8 * K^8 ≤ sizeR n := by
    rw [sizeR]
    linarith only [hR.absorb (by decide : 8 < 10),hR.large,show 0 ≤ K^8 by positivity]
  have h2 := he.trans (le_self_pow₀ h1 (by decide : 8 ≠ 0))
  exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg (sizeR n))).trans_eq (by ring)

theorem large_cross (hr : 0 < R) (hn : 0 < a)
    (h₁ : a * |b| < R) (h₂ : a * |c| < R)
    (hg : 2 * R ≤ a * |d|) : R ≤ a * |b+c-2*d| := by
  have h1 := abs_lt.mp (show |a*b| < R by rwa [abs_mul,abs_of_pos hn])
  have h2 := abs_lt.mp (show |a*c| < R by rwa [abs_mul,abs_of_pos hn])
  rw [← abs_of_pos hn, ← abs_mul] at hg ⊢
  rw [le_abs] at hg ⊢
  rcases hg with hg|hg
  · right; linarith only [hg,h1.2,h2.2,hr]
  left; linarith only [hg,h1.1,h2.1,hr]

theorem Sharp.force_tall (h : Sharp A u K k i j) (H : Family A u K τ) (hr : 0 < R)
    (hk : Regular K u k) (hi : Regular K u i) (hj : Regular K u j)
    (ha : R ≤ 4 * K^5 * sizeR n ^ 2 * rms (col A u k i))
    (hki : ¬Tall A u R k i) (hkj : ¬Tall A u R k j) : Tall A u R i j := by
  have hp := H.range.pos
  have hn := size_pos n
  rw [Tall,H.edge_eq (hk.ne hp) (hi.ne hp) (hj.ne hp)]
  apply large_cross hr (by positivity) (lt_of_not_ge hki) (lt_of_not_ge hkj)
  have hl := mul_le_mul_of_nonneg_right H.range.spare_eight (abs_nonneg (link A u k i j))
  linarith only [hl,h.transmit ha hp]

structure Seed (A : Sample (Pos n)) (u : Full n) (K R τ : ℝ) (S : Finset (Pos n)) : Prop where
  sub : S ⊆ pool K u
  large : 8000 * (τ * sizeR n) ≤ (#S:ℝ)
  tall : ∀ i ∈ S, Mostly ((#S:ℝ) / 500) S (Tall A u R i)

end Bernoulli.Pole
