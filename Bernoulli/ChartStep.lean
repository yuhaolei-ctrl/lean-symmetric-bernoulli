module

public import Bernoulli.FrameIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The arithmetic test for extending an integral factorization
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

namespace Chart

variable {A : Mat I} {C : Chart A h} {a x : I → ℤ} {d : ℤ}

/-- The new coordinate has value t in the quotient by the old coordinates.
The other coordinates of the new column are a. -/
def Pass (C : Chart A h) (t : ℕ) (a x : I → ℤ) (d : ℤ) :=
  ∃ (w : I → ℤ) (b : ℤ), x = C.Rᵀ *ᵥ (C.D *ᵥ a + (t:ℤ) • w) ∧
    d = (a ⬝ᵥ C.D *ᵥ a) + 2*(t:ℤ)*(a ⬝ᵥ w) + (t:ℤ)^2 * b

theorem bal (C : Chart A h) (v y : I → ℤ) :
    v ⬝ᵥ C.D *ᵥ y = y ⬝ᵥ C.D *ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,C.symm,dotProduct_comm]

theorem Pass.regenerate (p : C.Pass t a x d) (v : I → ℤ) :
    C.Pass t (a + (t:ℤ) • v) x d := by
  obtain ⟨w,b,rfl,rfl⟩ := p
  refine ⟨w - C.D *ᵥ v,b-2*(v ⬝ᵥ w)+(v ⬝ᵥ C.D *ᵥ v),?_,?_⟩
  · apply congrArg C.Rᵀ.mulVec
    rw [mulVec_add,mulVec_smul,smul_sub,add_assoc,add_sub_cancel]
  rw [mulVec_add,mulVec_smul,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_sub,dotProduct_sub,
    C.bal v a]
  simp only [smul_eq_mul]
  ring

theorem pass_same {a' : I → ℤ} (he : reduceVec t a = reduceVec t a') :
    C.Pass t a x d ↔ C.Pass t a' x d := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := congruence he.symm
    exact h.regenerate v
  intro h
  obtain ⟨v,rfl⟩ := congruence he
  exact h.regenerate v

def modulus (h t : ℕ) := t^2*h

theorem Pass.move (p : C.Pass t a x d) (u : I → ℤ) (k : ℤ) :
    C.Pass t a (x + (modulus h t:ℤ) • u) (d + (modulus h t:ℤ) * k) := by
  obtain ⟨w,b,rfl,rfl⟩ := p
  obtain ⟨v,hv⟩ := C.hits u
  refine ⟨w + (t:ℤ) • v,b + h*k - 2*(a ⬝ᵥ v),?_,?_⟩
  · simp only [smul_add,mulVec_add,mulVec_smul,hv,smul_smul,modulus,Nat.cast_mul,
      sq,mul_assoc,add_assoc]
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,modulus,Nat.cast_mul,Nat.cast_pow]
  ring

theorem pass_equal {x' : I → ℤ} {d' : ℤ}
    (hx : reduceVec (modulus h t) x = reduceVec (modulus h t) x')
    (hd : (d:ZMod (modulus h t)) = d') : C.Pass t a x d ↔ C.Pass t a x' d' := by
  constructor
  · intro p
    obtain ⟨u,rfl⟩ := congruence hx.symm
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hd
    rw [show d' = d + (modulus h t:ℤ)*k by rw [← hk,add_sub_cancel]]
    exact p.move u k
  intro p
  obtain ⟨u,rfl⟩ := congruence hx
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hd.symm
  rw [show d = d' + (modulus h t:ℤ)*k by rw [← hk,add_sub_cancel]]
  exact p.move u k

end Chart

end Bernoulli.Frame
