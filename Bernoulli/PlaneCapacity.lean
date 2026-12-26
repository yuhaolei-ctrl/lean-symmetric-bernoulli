module

public import Bernoulli.PrimeChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximizing the number of points over all admissible residual scales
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
abbrev Source (n : ℕ) := Sample (Idx n) × Set (Vec n)
variable {o : Source n} {Z : Finset (Source n)}

def allows (K : ℝ) (o : Source n) : Set ℕ :=
  {m | m = 0 ∨ ∃ S F, Start o.1 o.2 K S F ∧ #F = m}

noncomputable def capacity (K : ℝ) (o : Source n) := sSup (allows K o)

theorem allows_zero (K : ℝ) (o : Source n) : (allows K o).Nonempty := ⟨0,Or.inl rfl⟩

theorem allows_upper (ha : Pass H l u v o.1) (hz : Zone n l u)
    {m : ℕ} (h : m ∈ allows K o) : (m:ℝ) ≤ exp (4*band n u 1) := by
  rcases h with rfl|⟨S,F,hf,rfl⟩
  · rw [Nat.cast_zero]; exact (exp_pos _).le
  exact hf.size ha hz

theorem allows_bdd (ha : Pass H l u v o.1) (hz : Zone n l u) (K : ℝ) :
    BddAbove (allows K o) :=
  ⟨⌊exp (4*band n u 1)⌋₊,fun _ h => Nat.le_floor (allows_upper ha hz h)⟩

theorem capacity_mem (ha : Pass H l u v o.1) (hz : Zone n l u) (K : ℝ) :
    capacity K o ∈ allows K o :=
  Nat.sSup_mem (allows_zero K o) (allows_bdd ha hz K)

theorem capacity_bound (ha : Pass H l u v o.1) (hz : Zone n l u) (K : ℝ) :
    (capacity K o:ℝ) ≤ exp (4*band n u 1) := allows_upper ha hz (capacity_mem ha hz K)

theorem Start.capacity_ge (h : Start A L K S F) (ha : Pass H l u v A) (hz : Zone n l u) :
    #F ≤ capacity K (A,L) :=
  le_csSup (allows_bdd (o := (A,L)) ha hz K) (Or.inr ⟨_,_,h,rfl⟩)

structure Active (o : Source n) (H : Columns n) (l u v : ℕ) : Prop where
  pass : Pass H l u v o.1
  complete : Complete (intBits o.1) o.2

structure Layer (o : Source n) (H : Columns n) (l u v : ℕ) (K : ℝ) (d : ℕ) : Prop
    extends Active o H l u v where
  low : d ≤ capacity K o
  high : capacity K o ≤ 2*d

theorem Layer.obtain_family (h : Layer o H l u v K d₀) (hz : Zone n l u) (hd : 0 < d₀) :
    ∃ S F, Start o.1 o.2 K S F ∧ d₀ ≤ #F := by
  have hl := h.low
  have he := capacity_mem h.pass hz K
  rcases he with hh|⟨S,F,hf,hh⟩
  · omega
  exact ⟨S,F,hf,hl.trans_eq hh.symm⟩

theorem Layer.limited (h : Layer o H l u v K d₀) (hz : Zone n l u) (hk : Budget n K) :
    Limited (original o.1 o.2) K (first o.1) (lastPoint o.1) (2*d₀) :=
  fun _ _ hb => (Start.capacity_ge ⟨hb,hk,original_sound h.pass h.complete⟩
    h.pass hz).trans h.high

end Bernoulli.Plane
