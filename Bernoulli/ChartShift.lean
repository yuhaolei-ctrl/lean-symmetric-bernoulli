module

public import Bernoulli.ChartStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation of the border by an integral change of basis
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

namespace Chart

variable {A : Mat I} {C : Chart A h} {a x : I → ℤ} {d : ℤ}

def shift (A : Mat I) (x k : I → ℤ) : ℤ := 2 * (x ⬝ᵥ k) + k ⬝ᵥ A *ᵥ k

theorem push (C : Chart A h) (k : I → ℤ) :
    A *ᵥ k = C.Rᵀ *ᵥ C.D *ᵥ C.R *ᵥ k := by
  rw [mulVec_mulVec,mulVec_mulVec,← C.matrix]

theorem dot_push (C : Chart A h) (k v : I → ℤ) :
    k ⬝ᵥ C.Rᵀ *ᵥ v = (C.R *ᵥ k) ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose]

theorem Pass.shifted (p : C.Pass t a x d) (k : I → ℤ) :
    C.Pass t (a + C.R *ᵥ k) (x + A *ᵥ k) (d + shift A x k) := by
  obtain ⟨w,b,rfl,rfl⟩ := p
  refine ⟨w,b,?_,?_⟩
  · rw [C.push k,← mulVec_add]
    apply congrArg C.Rᵀ.mulVec
    rw [mulVec_add,add_right_comm]
  rw [shift,dotProduct_comm _ k,C.push k,C.dot_push,C.dot_push,add_dotProduct,
    add_dotProduct,mulVec_add,dotProduct_add,dotProduct_add,dotProduct_add,
    dotProduct_smul,smul_eq_mul,C.bal (C.R *ᵥ k) a]
  ring

theorem pass_shifted (k : I → ℤ) :
    C.Pass t (a + C.R *ᵥ k) (x + A *ᵥ k) (d + shift A x k) ↔ C.Pass t a x d := by
  refine ⟨fun p => ?_,fun p => p.shifted k⟩
  have hp := p.shifted (-k)
  have he : shift A (x + A *ᵥ k) (-k) = -shift A x k := by
    rw [shift,shift,mulVec_neg,neg_dotProduct,dotProduct_neg,dotProduct_neg,add_dotProduct,
      dotProduct_comm (A *ᵥ k)]
    ring
  rw [he,mulVec_neg,mulVec_neg,add_neg_cancel_right,add_neg_cancel_right,add_neg_cancel_right] at hp
  exact hp

omit [DecidableEq I] [Fintype I] in
theorem reduce_add (v w : I → ℤ) : reduceVec q (v+w) = reduceVec q v + reduceVec q w :=
  funext fun _ => Int.cast_add _ _

omit [DecidableEq I] in
theorem reduce_apply (A : Mat I) (k : I → ℤ) :
    reduceVec q (A *ᵥ k) = (A.map (Int.castRingHom (ZMod q))) *ᵥ reduceVec q k :=
  funext (RingHom.map_mulVec (Int.castRingHom (ZMod q)) A k)

omit [DecidableEq I] in
theorem reduce_shift (A : Mat I) (x k : I → ℤ) :
    (shift A x k : ZMod q) = Orbit.offset (A.map (Int.castRingHom (ZMod q))) (reduceVec q x)
      (reduceVec q k) := by
  rw [shift,Orbit.offset,← reduce_apply]
  simp only [dotProduct,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,reduceVec]

end Chart

end Bernoulli.Frame
