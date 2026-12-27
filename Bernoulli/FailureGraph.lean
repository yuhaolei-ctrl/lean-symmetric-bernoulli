module

public import Bernoulli.ColumnAnchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data for the dense directed graph of unsuccessful tests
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
variable {θ σ φ ψ M : ℝ}

structure Arena (A : Sample (Pos n)) (u : Full n) (K τ R L b : ℝ) (k : Pos n) : Prop where
  fam : Family A u K τ
  tab : Table A u K R
  pivot : Regular K u k
  pos : 0 < L
  budget : τ * sizeR n ≤ b
  small : score (K^500) A < (τ * sizeR n)^3

structure Stalk (A : Sample (Pos n)) (u : Full n) (K R L : ℝ) (k i : Pos n) : Prop where
  reg : Regular K u i
  tall : Tall A u R k i
  comp : ComparableCol A u K L k i

structure Failed (A : Sample (Pos n)) (u : Full n) (K R L : ℝ) (k i j : Pos n) : Prop where
  tri : Triangle A u K R k i j
  miss : ¬ Works (K^500) A k i j
  low : L ≤ K^9 * |link A u k i j|
  high : |link A u k i j| ≤ K^9 * L

def Web (b : ℝ) (S : Finset (Pos n)) (D : Pos n → Pos n → Prop) :=
  ∀ i ∈ S, Mostly b S (D i)

theorem Web.shrink {D : Pos n → Pos n → Prop} (h : Web b S D) (hs : T ⊆ S) : Web b T D :=
  fun i hi => (h i (hs hi)).shrink hs

theorem Arena.plenty (G : Arena A u K τ R L b k) : 100 ≤ b :=
  G.fam.range.plenty.trans G.budget

theorem Arena.bpos (G : Arena A u K τ R L b k) : 0 < b :=
  G.fam.range.budget.trans_le G.budget

theorem Arena.hp (G : Arena A u K τ R L b k) : 0 < K := G.fam.range.pos

theorem Arena.pivot_ne (G : Arena A u K τ R L b k) : u k ≠ 0 := G.pivot.ne G.hp

theorem Failed.det (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k) :
    K^200 * |det2 A u k i j| ≤ max (rms (arm A u k i j)) (rms (arm A u k j i)) :=
  h.tri.failure G.fam G.tab h.miss

theorem Failed.sym (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k) :
    link A u k i j = link A u k j i :=
  G.fam.link_symm G.pivot_ne (h.tri.hi.ne G.hp) (h.tri.hj.ne G.hp)

end Bernoulli.Pole
