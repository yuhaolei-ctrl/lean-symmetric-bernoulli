module

public import Bernoulli.ChartShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing over residue classes produces an invariant test
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

namespace Chart

variable {A : Mat I} {C : Chart A h} {a x : I → ℤ} {d : ℤ}

instance modulus_pos {h t : ℕ} [NeZero h] [NeZero t] : NeZero (modulus h t) :=
  ⟨Nat.ne_of_gt <| Nat.mul_pos (pow_pos (NeZero.pos _) _) (NeZero.pos _)⟩

variable [NeZero h] [NeZero t]

noncomputable def ways (C : Chart A h) (t : ℕ) [NeZero t] (x : I → ℤ) (d : ℤ) :=
  ∑ a : I → ZMod t, ind (C.Pass t (rep a) x d)

omit [NeZero h] in
theorem ways_pos (C : Chart A h) (t : ℕ) [NeZero t] (x : I → ℤ) (d : ℤ) :
    0 ≤ C.ways t x d := sum_nonneg fun _ _ => ind_nonneg _

omit [NeZero h] in
theorem ways_eq {x' : I → ℤ} {d' : ℤ}
    (hx : reduceVec (modulus h t) x = reduceVec (modulus h t) x')
    (hd : (d:ZMod (modulus h t)) = d') : C.ways t x d = C.ways t x' d' := by
  unfold ways
  apply sum_congr rfl
  intro a _
  rw [pass_equal hx hd]

omit [NeZero h] in
theorem ways_stable (C : Chart A h) (t : ℕ) [NeZero t] (x k : I → ℤ) (d : ℤ) :
    C.ways t (x + A *ᵥ k) (d + shift A x k) = C.ways t x d := by
  unfold ways
  symm
  apply Fintype.sum_equiv (Equiv.addRight (reduceVec t (C.R *ᵥ k)))
  intro a
  have he : reduceVec t (rep (a + reduceVec t (C.R *ᵥ k))) =
      reduceVec t (rep a + C.R *ᵥ k) := by rw [reduce_add,reduce_rep,reduce_rep]
  exact congrArg ind (propext ((pass_same he).trans (pass_shifted k)).symm)

noncomputable def test (C : Chart A h) (t : ℕ) [NeZero t] :
    Orbit.Test (A.map (Int.castRingHom (ZMod (modulus h t)))) where
  val x d := C.ways t (rep x) d.val
  nonneg x d := C.ways_pos _ _ _
  stable x d k := by
    refine Eq.trans ?_ (C.ways_stable t (rep x) (rep k) d.val)
    apply ways_eq
    · rw [reduce_rep,reduce_add,reduce_apply,reduce_rep,reduce_rep]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_add,reduce_shift,
      Int.cast_natCast,ZMod.natCast_zmod_val,reduce_rep,reduce_rep]

theorem test_eval (C : Chart A h) (t : ℕ) [NeZero t] (x : I → ℤ) (d : ℤ) :
    (C.test t).val (reduceVec (modulus h t) x) d = C.ways t x d :=
  ways_eq (reduce_rep _) (by rw [Int.cast_natCast,ZMod.natCast_zmod_val])

end Chart

end Bernoulli.Frame
