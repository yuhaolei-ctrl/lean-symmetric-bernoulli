module

public import Bernoulli.DenseSeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common magnitude for columns via a typical anchor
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

def ComparableCol (A : Sample (Pos n)) (u : Full n) (K L : ℝ) (k i : Pos n) :=
  L ≤ K^6 * rms (col A u k i) ∧ rms (col A u k i) ≤ K^6 * L

theorem Sharp.compare (ha : Sharp A u K k i j) (hb : Sharp A u K k j i)
    (H : Family A u K τ) (hk : Regular K u k) (hi : Regular K u i) (hj : Regular K u j) :
    ComparableCol A u K (rms (col A u k j)) k i := by
  have hp := H.range.pos
  have he := H.link_symm (hk.ne hp) (hi.ne hp) (hj.ne hp)
  unfold Sharp at ha
  rw [he] at ha
  constructor
  · exact hb.1.trans ((mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ K^3)).trans_eq
      (by ring))
  exact ha.1.trans ((mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ K^3)).trans_eq
    (by ring))

theorem Family.anchor (H : Family A u K τ) (hk : Regular K u k) (hs : S ⊆ pool K u)
    (hn : ∀ i ∈ S, k ≠ i) (hl : 0 < (#S:ℝ)) :
    ∃ L, 0 < L ∧ Mostly (4 * (τ * sizeR n)) S (ComparableCol A u K L k) := by
  have hm (i) (hi : i ∈ S) := H.sharp_many hk (in_pool.mp (hs hi)) (hn i hi) hs
  obtain ⟨j,hj,hh⟩ := Mostly.transpose (D := fun i j => Sharp A u K k i j) hm hl
  have hp := H.range.pos
  have hj' := in_pool.mp (hs hj)
  have he := rms_pos (H.col_ne (hk.ne hp) (hj'.ne hp) (hn j hj).symm)
  refine ⟨_,he,?_⟩
  have hb := (hh.both (hm j hj)).raise (show 2 * (τ * sizeR n) + 2 * (τ * sizeR n)
      ≤ 4 * (τ * sizeR n) by linarith)
  exact hb.imp fun i hi hg =>
    hg.1.compare hg.2 H hk (in_pool.mp (hs hi)) hj'

theorem ComparableCol.control (hc : ComparableCol A u K L k i) (h : Sharp A u K k i j)
    (hK : 0 < K) :
    L ≤ K^9 * |link A u k i j| ∧ |link A u k i j| ≤ K^9 * L := by
  constructor
  · exact hc.1.trans ((mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ K^6)).trans_eq
      (by ring))
  exact h.2.trans ((mul_le_mul_of_nonneg_left hc.2 (by positivity : 0 ≤ K^3)).trans_eq
    (by ring))

end Bernoulli.Pole
