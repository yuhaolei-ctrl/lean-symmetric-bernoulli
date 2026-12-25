module

public import Bernoulli.SmallMinor
import Mathlib.Tactic.Positivity

/-!
# Anti-concentration at primes beyond the exponential range

Any nonzero kernel vector modulo a prime of a nonsingular zero-one matrix
has small atoms, deterministically. Neither the corank nor the height of
a lift of the vector enters this estimate.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ℕ} [Fact q.Prime]

theorem atom_minor {B : Sample ι} (hb : ¬BitSingular B)
    {v : ι → ZMod q} (hn : v ≠ 0) (hv : binary (ZMod q) B *ᵥ v = 0) :
    ∃ r : ℕ, q ≤ (Fintype.card ι + 1)^(2*r) ∧
      collision (walk v univ) ≤ (1/2:ℝ)^r := by
  obtain ⟨I,R,hc,he,hr,hw⟩ := signed_representation v
  let D := intBits B * R
  let w : I → ZMod q := fun j => v j.val
  have hw' : w ≠ 0 := by
    intro h
    apply hn
    rw [← hw,show (fun j : I => v j.val) = 0 from h,mulVec_zero]
  have hd : Function.Injective (D.map (Int.castRingHom ℝ)).mulVec := by
    have hri : Function.Injective (R.map (Int.castRingHom ℝ)).mulVec := by
      apply injective_col_block (fun i : I => i.val)
      change (R.submatrix (fun i : I => i.val) id).map (Int.castRingHom ℝ) = 1
      rw [he,Matrix.map_one _ (map_zero _) (map_one _)]
    have hi : Function.Injective (bits B).mulVec := by
      rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact hb
    intro x y h
    unfold D at h
    rw [Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec] at h
    change (Int.castRingHom ℝ).mapMatrix (intBits B) *ᵥ _ =
      (Int.castRingHom ℝ).mapMatrix (intBits B) *ᵥ _ at h
    rw [cast_bits] at h
    exact hri (hi h)
  have hz : D.map (Int.castRingHom (ZMod q)) *ᵥ w = 0 := by
    unfold D
    rw [Matrix.map_mul,← mulVec_mulVec]
    unfold w
    rw [hw]
    change (Int.castRingHom (ZMod q)).mapMatrix (intBits B) *ᵥ v = 0
    rwa [cast_binary]
  have h := modular_witness D hd hw' hz (prod_entry_bound B hr)
  rw [Fintype.card_coe] at h
  refine ⟨#I,h.trans ?_,hc⟩
  rw [pow_mul,sq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((card_le_univ I).trans (Nat.le_succ _))
    (Nat.le_succ _)) _

theorem giant_atom {B : Sample ι} (hb : ¬BitSingular B)
    (hq : (Fintype.card ι + 1)^(4*k) < q)
    {v : ι → ZMod q} (hn : v ≠ 0) (hv : binary (ZMod q) B *ᵥ v = 0)
    (a : ZMod q) : atom (walk v univ) a ≤ (1/2:ℝ)^k := by
  obtain ⟨r,hr,hc⟩ := atom_minor hb hn hv
  have hk : 2*k ≤ r := by
    by_contra! h
    exact hq.not_ge (hr.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h := (atom_sq_le (walk v univ) a).trans
    (hc.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  rw [mul_comm 2 k,pow_mul] at h
  exact le_of_sq_le_sq h (by positivity)

end Bernoulli
