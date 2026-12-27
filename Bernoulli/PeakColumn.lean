module

public import Bernoulli.PeakTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a large column at each pivot and transmitting its size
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

theorem Peak.column (h : Peak A u K R) (H : Family A u K τ) (hk : Regular K u k) :
    ∃ i, Regular K u i ∧ k ≠ i ∧ R ≤ 4 * K * sizeR n * rms (col A u k i) := by
  obtain ⟨i,j,hi,hj,he⟩ := h.attained
  have hp := H.range.pos
  have h1 := H.edge_size (hk.ne hp) (hi.ne hp) (hj.ne hp)
  have h2 := link_point hp hi A k i
  have h3 := link_point hp hj A k j
  rw [link_diag] at h2 h3
  have h4 := link_point hp hj A k i
  have hex : ∃ t, Regular K u t ∧ R ≤ 4 * K * sizeR n * rms (col A u k t) := by
    by_contra! hn
    linarith only [he,h1,h2,h3,h4,hn i hi,hn j hj]
  obtain ⟨t,ht,hs⟩ := hex
  refine ⟨t,ht,?_,hs⟩
  intro e
  subst t
  rw [col_same,rms_zero,mul_zero] at hs
  exact h.pos.not_ge hs

theorem Peak.typical_col (h : Peak A u K R) (H : Family A u K τ) (hk : Regular K u k)
    (hs : S ⊆ pool K u) :
    Mostly (2 * (τ * sizeR n)) S
      (fun i => R ≤ 4 * K^5 * sizeR n ^ 2 * rms (col A u k i)) := by
  obtain ⟨t,ht,hkt,hr⟩ := h.column H hk
  have hp := H.range.pos
  have hn := size_pos n
  apply (H.sharp_many hk ht hkt hs).imp
  intro i hi hti
  have he := H.link_symm (hk.ne hp) (ht.ne hp) ((in_pool.mp (hs hi)).ne hp)
  have ha := hti.1
  rw [he] at ha
  calc
    R ≤ 4 * K * sizeR n * rms (col A u k t) := hr
    _ ≤ 4 * K * sizeR n * (K^3 * |link A u k i t|) := by gcongr
    _ ≤ 4 * K * sizeR n * (K^3 * (K * sizeR n * rms (col A u k i))) := by
      gcongr
      exact link_point hp ht A k i
    _ = _ := by ring

theorem Sharp.transmit (h : Sharp A u K k i j)
    (hr : R ≤ 4 * K^5 * sizeR n ^ 2 * rms (col A u k i)) (hk : 0 < K) :
    R ≤ 4 * K^8 * sizeR n ^ 2 * |link A u k i j| := by
  exact hr.trans ((mul_le_mul_of_nonneg_left h.1 (by positivity :
    0 ≤ 4 * K^5 * sizeR n ^ 2)).trans_eq (by ring))

end Bernoulli.Pole
