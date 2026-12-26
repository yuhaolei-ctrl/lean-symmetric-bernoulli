module

public import Bernoulli.MarkCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A singular modular basis marks its target lattice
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

theorem basis_flag [Fact p.Prime] (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hl : X.L = sheet (grid L₀)) (hd : (reduced p (basisMatrix L₀ P Q)).det = 0) :
    Flag p (rebase X P Q).L := by
  obtain ⟨a,b,ha,hb⟩ := reduced_hit hd
  have he : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨(p:ℝ)⁻¹ • realVec a,?_,nonstandard he ha,⟨a,smul_inv_smul₀ (by positivity) _⟩⟩
  change switchMat P Q *ᵥ ((p:ℝ)⁻¹ • realVec a) ∈ X.L
  rw [hl,sheet_grid]
  refine ⟨b,?_⟩
  rw [mulVec_mulVec,← basis_eq h hp hq hl,mulVec_smul,over_vec,hb,realVec_smul,
    Int.cast_natCast,inv_smul_smul₀ (by positivity)]

variable [Fact p.Prime]

noncomputable def direction (a : Idx n → ZMod p) : Option (ZMod p) :=
  if a right = 0 then none else some (a left / a right)

def normal (n : ℕ) (k : Option (ZMod p)) : Idx n → ZMod p :=
  match k with
  | none => Pi.single right 1
  | some c => Pi.single left 1 - c • Pi.single right 1

theorem normal_ordinary (k : Option (ZMod p)) (i : Fin n) :
    normal n k (ordinary i) = 0 := by
  cases k <;> simp [normal,ordinary,left,right]

theorem normal_ne (k : Option (ZMod p)) : normal n k ≠ 0 := by
  intro he
  cases k with
  | none => simpa [normal] using congrFun he right
  | some c => simpa [normal,left,right,Pi.single_apply] using congrFun he left

theorem normal_dot (v : Idx n → ZMod p) : normal n (direction v) ⬝ᵥ v = 0 := by
  rw [direction]
  split
  · next he => rw [normal,single_one_dotProduct,he]
  next he =>
    rw [normal,sub_dotProduct,single_one_dotProduct,smul_dotProduct,single_one_dotProduct,
      smul_eq_mul,div_mul_cancel₀ _ he,sub_self]

end Bernoulli.Plane
