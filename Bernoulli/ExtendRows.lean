module

public import Bernoulli.PlaneRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the order of a character from a family of short relations
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open Matrix
variable {A : Sample (Fin n)} {η : Fin n → Fin n → ℤ}

def combine (A : Sample (Fin n)) (η : Fin n → Fin n → ℤ) (i : Fin n) :=
  ∑ j, intBits A i j • η j

theorem combine_apply {G : Type} [AddCommGroup G] [Module ℤ G]
    (A : Sample (Fin n)) (η : Fin n → Fin n → ℤ)
    (f : (Fin n → ℤ) →ₗ[ℤ] G) (i : Fin n) :
    f (combine A η i) = ∑ j, intBits A i j • f (η j) := by
  rw [combine,map_sum]
  exact sum_congr rfl fun j _ => map_zsmul f (intBits A i j) (η j)

omit [NeZero q] in
theorem combine_killed {z : Fin n → ZMod q} (hv : z ∈ Profile.nullGroup q A)
    (he : ∀ i, pairing v (η i) = z i) (i : Fin n) :
    pairing v (combine A η i) = 0 := by
  rw [combine_apply]
  simp_rw [he,zsmul_eq_mul]
  refine Eq.trans ?_ (congrFun (Profile.mem_nullGroup.mp hv) i)
  apply sum_congr rfl
  intro j _
  simp only [intBits,Matrix.of_apply,binary_apply]
  cases A s(i,j) <;> simp

theorem combine_detect (ha : ¬BitSingular A) {f : (Fin n → ℤ) →ₗ[ℤ] ℤ}
    {i : Fin n} (h : f (η i) ≠ 0) : ∃ j, f (combine A η j) ≠ 0 := by
  by_contra! hh
  have he : intBits A *ᵥ (f ∘ η) = 0 := by
    funext j
    have h0 := hh j
    rw [combine_apply] at h0
    exact h0
  have hf := int_injective (int_det_ne ha) (he.trans (mulVec_zero _).symm)
  exact h (congrFun hf i)

theorem append_cost {z : Fin n → ℤ} {b : ℝ}
    {f : (Fin n → ℤ) →ₗ[ℤ] ℤ} (hf : U ≤ f.ker) (hn : f z ≠ 0)
    (hb : lengthSq z ≤ exp b) : logSq (grow U z) ≤ logSq U + b := by
  have ht := distance_bound f hf hn U.zero_mem 1
  rw [Int.cast_one,one_pow,one_mul,one_smul,sub_zero] at ht
  have hu : (0:ℝ) < sqvol U := Int.cast_pos.mpr (sqvol_pos _)
  have hh := log_le_log (Int.cast_pos.mpr (sqvol_pos _)) (ht.trans
    (mul_le_mul_of_nonneg_left hb hu.le))
  rw [log_mul hu.ne' (exp_pos _).ne',log_exp] at hh
  exact hh

omit [NeZero q] in
theorem killed_enlargement (hh : U ≤ (pairing v).ker) (hs : U ≤ V)
    (hr : finrank ℤ V = finrank ℤ U) (ha : ∀ i, η i ∈ V) :
    ∃ d : ℕ, 0 < d ∧ 2*log d ≤ logSq U ∧ ∀ i, d • pairing v (η i) = 0 := by
  obtain ⟨d,hd,hvol,hm⟩ := lattice_multiplier hs hr.symm
  have hp : (0:ℝ) < sqvol V := Int.cast_pos.mpr (sqvol_pos _)
  have he : logSq U = logSq V + 2*log d := by
    rw [logSq,logSq,hvol,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      log_mul hp.ne' (by positivity),log_pow]
    norm_num
  refine ⟨d,hd,by linarith only [he,logSq_nonneg V],?_⟩
  intro i
  have h := LinearMap.mem_ker.mp (hh (hm _ (ha i)))
  rwa [map_smul,natCast_zsmul] at h

end Bernoulli.Cube
