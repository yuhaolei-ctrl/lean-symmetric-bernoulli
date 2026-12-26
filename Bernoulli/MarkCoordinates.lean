module

public import Bernoulli.AllTrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral coordinates of candidate bases in a maximal extension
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

noncomputable def coords (L₀ : Form n) (z : Vec n) : Idx n → ℤ :=
  fun i => ⌊(over L₀ *ᵥ z) i⌋

theorem coords_cast (hz : Z ∈ sheet (grid L₀)) :
    realVec (coords L₀ Z) = over L₀ *ᵥ Z := by
  obtain ⟨v,hv⟩ := sheet_grid.mp hz
  funext i
  rw [realVec,coords,hv,realVec,Int.floor_intCast]

noncomputable def basisMatrix (L₀ : Form n) (P Q : Point n) : Form n :=
  Matrix.of fun i j => coords L₀ (placed P Q j) i

theorem basis_eq (h : Sound X) (hp : Valid X P) (hq : Valid X Q)
    (hl : X.L = sheet (grid L₀)) :
    over (basisMatrix L₀ P Q) = over L₀ * switchMat P Q := by
  ext i j
  have hm : placed P Q j ∈ X.L := by
    rcases j with _|(_|j)
    · exact hq.mem
    · exact hp.mem
    exact h.axis_mem _
  rw [hl] at hm
  exact congrFun (coords_cast hm) i

def reduced (p : ℕ) (T : Form n) : Matrix (Idx n) (Idx n) (ZMod p) :=
  (Int.castRingHom (ZMod p)).mapMatrix T

theorem reduced_apply (T : Form n) (a₁ : Idx n → ℤ) (p : ℕ) :
    reduceVec p (T *ᵥ a₁) = reduced p T *ᵥ reduceVec p a₁ :=
  funext (RingHom.map_mulVec (Int.castRingHom (ZMod p)) _ a₁)

theorem reduced_hit [Fact p.Prime] (hd : (reduced p L₀).det = 0) :
    ∃ a b : Idx n → ℤ, reduceVec p a ≠ 0 ∧ L₀ *ᵥ a = (p:ℤ) • b := by
  obtain ⟨v,hn,hv⟩ := exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨a,ha⟩ := reduce_surj v
  have he : reduceVec p (L₀ *ᵥ a) = 0 := by rw [reduced_apply,ha,hv]
  obtain ⟨b,hb⟩ := (reduce_zero _).mp he
  exact ⟨a,b,ha.symm ▸ hn,hb⟩

theorem nonstandard (hp : 0 < p) (ha : reduceVec p a₁ ≠ 0) :
    ¬Standard ((p:ℝ)⁻¹ • realVec a₁) := by
  rintro ⟨v,hv⟩
  apply ha
  refine (reduce_zero a₁).mpr ⟨v,?_⟩
  have he : realVec a₁ = realVec ((p:ℤ) • v) := by
    rw [realVec_smul,Int.cast_natCast,← hv,smul_inv_smul₀ (by positivity)]
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun he i)

end Bernoulli.Plane
