module

public import Bernoulli.GridMinimum
import Mathlib.Tactic.Linarith

/-!
# A common subspace for inexpensive extensions

Compare the minimizer at price b^2 with every competitor at price b.
If the cost excess is less than log b, the intersection has full rank
in the common subspace. The excess also controls its index.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Matrix Submodule

variable {I : Type} [Fintype I] {b : ℕ} {U V T : Grid I}

theorem common_loss (hb : 0 < b) (h : Cheapest T (b*b) U) (_hv : T ≤ V) :
    charge (b*b) (U ⊓ V) - charge (b*b) U +
      ((finrank ℤ U:ℝ) - finrank ℤ (U ⊓ V : Grid I)) * Real.log b ≤
        charge b V - charge b (minimum T b) := by
  rw [charge_square hb,charge_square hb]
  have hh := (minimum_spec T hb).le_charge hb (h.1.trans (le_sup_left : U ≤ U ⊔ V))
  linarith only [hh,charge_submod h.2.1 V b]

theorem common_rank (hb : 0 < b) (h : Cheapest T (b*b) U) (hv : T ≤ V)
    (hl : charge b V - charge b (minimum T b) < Real.log b) :
    finrank ℤ (U ⊓ V : Grid I) = finrank ℤ U ∧
      logSq (U ⊓ V) - logSq U ≤ charge b V - charge b (minimum T b) := by
  have ht := common_loss hb h hv
  have hr : finrank ℤ (U ⊓ V : Grid I) = finrank ℤ U := by
    refine le_antisymm (Submodule.finrank_mono inf_le_left) ?_
    by_contra! he
    have he' : (finrank ℤ (U ⊓ V : Grid I):ℝ) + 1 ≤ finrank ℤ U := by exact_mod_cast he
    have hh := h.le_charge (Nat.mul_pos hb hb) (le_inf h.1 hv)
    have hp := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b from hb) : (1:ℝ) ≤ b)
    linarith only [hh,ht,hl,mul_le_mul_of_nonneg_right he' hp]
  refine ⟨hr,?_⟩
  rw [charge,charge,hr] at ht
  linarith only [ht]

theorem lattice_multiplier (hv : V ≤ U) (hr : finrank ℤ V = finrank ℤ U) :
    ∃ d : ℕ, 0 < d ∧ sqvol V = sqvol U * (d:ℤ)^2 ∧ ∀ x ∈ U, (d:ℤ) • x ∈ V := by
  classical
  let e := finBasis ℤ U
  let u := finCongr hr.symm
  let b := (finBasis ℤ V).reindex u.symm
  obtain ⟨A,hA⟩ := factor_frame e (frame b) (fun j => hv (b j).property)
  have he : sqvol V = sqvol U * A.det^2 := by
    rw [← frame_sqvol b,hA,gram_change,frame_sqvol]
  have ht : A.det ≠ 0 := by
    intro hz
    have hp := sqvol_pos V
    rw [he,hz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨A.det.natAbs,Int.natAbs_pos.mpr ht,by rw [Int.natCast_natAbs,sq_abs]; exact he,?_⟩
  intro x hx
  have hh : A.det • x ∈ V := by
    let c := e.equivFun ⟨x,hx⟩
    have hc : frame e *ᵥ c = x := frame_apply e ⟨x,hx⟩
    have hy : frame b *ᵥ (A.adjugate *ᵥ c) ∈ V := by
      rw [frame_mul]
      exact Subtype.property _
    rw [hA,← mulVec_mulVec,mulVec_mulVec c A A.adjugate,
      Matrix.mul_adjugate,smul_mulVec,one_mulVec,mulVec_smul,hc] at hy
    exact hy
  rw [Int.natCast_natAbs]
  rcases le_total 0 A.det with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_smul]
    exact V.neg_mem hh

end Bernoulli.Parity
