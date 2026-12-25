module

public import Bernoulli.ResidueVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parities of short integral linear functionals

Use the lattice basis to lift simultaneous evaluations to a space
of dimension at most the lattice rank. Short residue representatives
keep the interpolation degree bounded.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Matrix Submodule

variable {I J : Type} [Fintype I] {L : Grid I} {b k K : ℕ}

noncomputable def evalMatrix (f : J → L →ₗ[ℤ] ℤ) : Matrix J (Fin (finrank ℤ L)) ℤ :=
  Matrix.of fun j i => f j (finBasis ℤ L i)

noncomputable def ruleParity (f : J → L →ₗ[ℤ] ℤ) : Residue L →ₗ[F] (J → F) :=
  ((evalMatrix f).map (Int.castRingHom F)).mulVecLin

theorem eval_int (f : J → L →ₗ[ℤ] ℤ) (v : L) :
    evalMatrix f *ᵥ (finBasis ℤ L).equivFun v = fun j => f j v := by
  funext j
  have he := congrArg (f j) ((finBasis ℤ L).sum_equivFun v)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  simp only [Matrix.mulVec,dotProduct,evalMatrix,Matrix.of_apply]
  exact (Finset.sum_congr rfl fun i _ => mul_comm (f j (finBasis ℤ L i)) _).trans he

theorem eval_mod (f : J → L →ₗ[ℤ] ℤ) (v : L) (j : J) :
    ruleParity f (reduce L v) j = (f j v:F) := by
  let y := (finBasis ℤ L).equivFun v
  change ((evalMatrix f).map (Int.castRingHom F) *ᵥ ((Int.castRingHom F) ∘ y)) j = _
  rw [← RingHom.map_mulVec,show evalMatrix f *ᵥ y = _ from eval_int f v]
  rfl

theorem eval_real (f : J → L →ₗ[ℤ] ℤ) (v : L) :
    realVec (fun j => f j v) ∈ LinearMap.range
      ((evalMatrix f).map (Int.castRingHom ℝ)).mulVecLin := by
  refine ⟨(Int.castRingHom ℝ) ∘ (finBasis ℤ L).equivFun v,?_⟩
  funext j
  rw [Matrix.mulVecLin_apply,← RingHom.map_mulVec,eval_int]
  rfl

theorem rule_lift {f : J → L →ₗ[ℤ] ℤ} (h : ∀ j, ShortRule b (f j))
    (hk : b * finrank ℤ L * 4^k ≤ K^2) :
    Lifts (ruleParity f) (ballDigits L k)
      (LinearMap.range ((evalMatrix f).map (Int.castRingHom ℝ)).mulVecLin) K := by
  rintro _ ⟨v,rfl,hv⟩
  refine ⟨fun j => f j v,eval_mod f v,?_,eval_real f v⟩
  intro j
  have ht := (h j v).trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg b))
  rw [← mul_assoc] at ht
  have hw : (f j v:ℝ)^2 ≤ (K:ℝ)^2 := ht.trans (by exact_mod_cast hk)
  have hh := sq_le_sq.mp hw
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] at hh
  exact_mod_cast hh

noncomputable def ruleCost (L : Grid I) (k K : ℕ) : ℝ :=
  totalLog (Residue L) - sizeLog (ballDigits L k) +
    (2:ℝ) * K * Real.log ((finrank ℤ L:ℝ)+1)

theorem rule_cost [Fintype J] [Nonempty J] {f : J → L →ₗ[ℤ] ℤ} (h : ∀ j, ShortRule b (f j))
    (hk : b * finrank ℤ L * 4^k ≤ K^2) :
    sizeLog (Set.range (coordinate (ruleParity f))) ≤ ruleCost L k K := by
  have hd := LinearMap.finrank_range_le ((evalMatrix f).map (Int.castRingHom ℝ)).mulVecLin
  rw [finrank_pi,Fintype.card_fin] at hd
  have ht := lift_rank (rule_lift h hk) hd 0
  rw [sums,pow_zero,one_mul] at ht
  have hs : 0 < (Set.range (coordinate (ruleParity f))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  have hv : 0 < (ballDigits L k).ncard := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    refine ⟨0,0,map_zero _,?_⟩
    rw [Submodule.coe_zero,lengthSq,realVec_zero,zero_dotProduct]
    positivity
  have hq : 0 < Nat.card (Residue L) := Nat.card_pos
  have he := Real.log_le_log (show (0:ℝ) <
      (((Set.range (coordinate (ruleParity f))).ncard * (ballDigits L k).ncard:ℕ):ℝ)
      by positivity) (Nat.cast_le.mpr ht)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at he
  push_cast at he
  unfold ruleCost sizeLog totalLog
  linarith only [he]

end Bernoulli.Parity
