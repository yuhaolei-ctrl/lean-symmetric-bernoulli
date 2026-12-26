module

public import Bernoulli.SurfaceInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the four residual values of a bordered triple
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
open Bernoulli.Plane
variable {P Q : Point n}

def rowAt (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :=
  headRow (relabel e A)

noncomputable def extra (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :=
  candidate (frame A e) (rowAt A e)

theorem Data.frame_inv (H : Data A u) (hn : u (head e) ≠ 0) :
    ¬BitSingular (frame A e) := by
  have hc := (corank_relabel e A).trans H.one
  exact (core_invertible_iff hc (mem_null_relabel e H.kernel) (comp_ne_zero e H.ne)).mpr hn

theorem Data.frame_fits (H : Data A u) (hn : u (head e) ≠ 0) :
    Fits Fresh (frame A e) (rowAt A e) :=
  (fitsFreshFirst_iff _).mpr ⟨(exceptional_relabel _ _).mpr H.exceptional,H.frame_inv hn⟩

theorem left_coord (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    (first (frame A e)).x = leafAt A e (lef e) := rfl

theorem right_coord (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    (lastPoint (frame A e)).x = leafAt A e (rig e) := rfl

theorem extra_coord (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    (extra A e).x = leafAt A e (head e) := rfl

theorem pair_value (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) (i j : Idx n) :
    form (intBits (frame A e)) (axis i) (axis j) = bits A (e (inr i)) (e (inr j)) := by
  rw [form_axis,over_bits,axis,mulVec_single_one]
  rfl

theorem left_value (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    residual (frame A e) (first (frame A e)) (first (frame A e)) =
      reduced A e (lef e) (lef e) :=
  congrArg (· - basePair (base A e) (leafAt A e (lef e)) (leafAt A e (lef e)))
    (pair_value A e left left)

theorem mixed_value (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    residual (frame A e) (first (frame A e)) (lastPoint (frame A e)) =
      reduced A e (lef e) (rig e) :=
  congrArg (· - basePair (base A e) (leafAt A e (lef e)) (leafAt A e (rig e)))
    (pair_value A e left right)

theorem right_value (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n) :
    residual (frame A e) (lastPoint (frame A e)) (lastPoint (frame A e)) =
      reduced A e (rig e) (rig e) :=
  congrArg (· - basePair (base A e) (leafAt A e (rig e)) (leafAt A e (rig e)))
    (pair_value A e right right)

theorem extra_value (hf : Fits Fresh (frame A e) (rowAt A e)) :
    residual (frame A e) (extra A e) (extra A e) =
      reduced A e (head e) (head e) :=
  congrArg (· - basePair (base A e) (leafAt A e (head e)) (leafAt A e (head e)))
    (candidate_self hf)

end Bernoulli.Pole
