module

public import Bernoulli.SharedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A modular Schur complement test for a new divisor
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

variable {x : I → Bool} {b : Bool}

theorem unit_disc (hc : q.Coprime (disc B)) :
    IsUnit (binary (ZMod q) B).det := by
  rw [← cast_binary,← RingHom.map_det,Int.coe_castRingHom]
  change IsUnit ((intBits B).det : ZMod q)
  have he := (ZMod.isUnit_iff_coprime _ q).mpr hc.symm
  rcases Int.natAbs_eq (intBits B).det with h|h
  · rw [h,Int.cast_natCast]
    exact he
  rw [h,Int.cast_neg,Int.cast_natCast]
  exact he.neg

variable {T : Matrix I I (ZMod q)}

omit [NeZero q] in
theorem schur_offset (hs : Tᵀ = T) (ht : IsUnit T.det) (x y : Vec I q) :
    (x + T *ᵥ y) ⬝ᵥ T⁻¹ *ᵥ (x + T *ᵥ y) = x ⬝ᵥ T⁻¹ *ᵥ x + offset T x y := by
  have he : (T *ᵥ y) ⬝ᵥ T⁻¹ *ᵥ x = x ⬝ᵥ y := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hs,mulVec_mulVec,
      mul_nonsing_inv _ ht,one_mulVec]
  rw [mulVec_add,mulVec_mulVec,nonsing_inv_mul _ ht,one_mulVec,
    dotProduct_add,add_dotProduct,add_dotProduct,he,dotProduct_comm (T *ᵥ y),offset]
  ring

noncomputable def divisorTest (hs : Tᵀ = T) (ht : IsUnit T.det) : Orbit.Test T where
  val x d := ind (d = x ⬝ᵥ T⁻¹ *ᵥ x)
  nonneg _ _ := ind_nonneg _
  stable x d k := by rw [schur_offset hs ht,add_left_inj]

theorem divisor_uniform (hs : Tᵀ = T) (ht : IsUnit T.det) :
    (divisorTest hs ht).mass = 1/(q:ℝ) := by
  rw [Orbit.Test.mass]
  refine Eq.trans ?_ (mean_const (Ω := Vec I q) _)
  congr 1
  funext x
  change mean (fun d => ind (d = x ⬝ᵥ T⁻¹ *ᵥ x)) = _
  rw [← prob_eq_mean,uniform_atom (fun x : ZMod q => x) (fun _ _ => rfl)
    Function.surjective_id,Nat.card_eq_fintype_card,ZMod.card]

theorem divisor_binary (hc : q.Coprime (disc B))
    (hs : (binary (ZMod q) B)ᵀ = binary (ZMod q) B) :
    (divisorTest hs (unit_disc hc)).binaryMean 0 0 =
      mean (fun x => mean (fun b => ind (q ∣ disc (border B (pack b x))))) := by
  unfold Orbit.Test.binaryMean
  congr 1
  funext x
  congr 1
  funext b
  rw [disc_dvd,binary_border,augment_det_unit (unit_disc hc),
    (unit_disc hc).mul_right_eq_zero,sub_eq_zero]
  simp [divisorTest,column]

end Bernoulli.Frame
