module

public import Bernoulli.PrimeDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projecting modulo the ordinary columns to force a prime mark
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
variable [Fact p.Prime]

noncomputable def proj (p : ℕ) [Fact p.Prime] (L₀ : Form n) (E G P : Point n) :=
  direction ((reduced p (basisMatrix L₀ E G))⁻¹ *ᵥ reduceVec p (coords L₀ P.z))

theorem equal_projection (h : (reduced p (basisMatrix L₀ E G)).det ≠ 0)
    (he : proj p L₀ E G P = proj p L₀ E G Q) :
    (reduced p (basisMatrix L₀ P Q)).det = 0 := by
  let T := reduced p (basisMatrix L₀ E G)
  let D := reduced p (basisMatrix L₀ P Q)
  let k := proj p L₀ E G P
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr h
  have hz : normal n k ᵥ* (T⁻¹*D) = 0 := by
    funext j
    change normal n k ⬝ᵥ (T⁻¹*D).col j = 0
    rw [col_mul_eq_mulVec_col]
    rcases j with _|(_|i)
    · change normal n (proj p L₀ E G P) ⬝ᵥ _ = 0
      rw [he]
      exact normal_dot _
    · exact normal_dot _
    have hh : D.col (inr (inr i)) = T *ᵥ Pi.single (ordinary i) 1 := by
      rw [mulVec_single_one]
      rfl
    rw [hh,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,dotProduct_single_one]
    exact normal_ordinary k i
  have hd : (T⁻¹*D).det = 0 := exists_vecMul_eq_zero_iff.mp ⟨_,normal_ne k,hz⟩
  rw [det_mul,mul_eq_zero] at hd
  exact hd.resolve_left (mul_ne_zero_iff.mp ((det_nonsing_inv_mul_det T hu).trans_ne
    one_ne_zero)).1

theorem partition_mark (h : Sound X) :
    ∃ color : Point n → Option (ZMod p), ∀ P Q, Valid X P → Valid X Q → color P = color Q →
      Flag p (rebase X P Q).L := by
  obtain ⟨L₀,_,hl⟩ := h.complete.basis h.inv
  by_cases he : ∃ E G, (reduced p (basisMatrix L₀ E G)).det ≠ 0
  · obtain ⟨E,G,he⟩ := he
    exact ⟨proj p L₀ E G,fun _ _ hp hq hc => basis_flag h hp hq hl (equal_projection he hc)⟩
  push Not at he
  exact ⟨fun _ => none,fun P Q hp hq _ => basis_flag h hp hq hl (he P Q)⟩

end Bernoulli.Plane
