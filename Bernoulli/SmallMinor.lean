module

public import Bernoulli.Dissociation
import Mathlib.Tactic.Positivity

/-!
# An integer minor witnessing a congruence

A modular relation among columns of a real-injective rectangular matrix
forces a nonzero square minor divisible by the modulus.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
theorem bounded_det (M : Matrix κ κ ℤ) {b : ℕ} (h : ∀ i j, |M i j| ≤ (b:ℤ)) :
    M.det.natAbs ≤ (Fintype.card κ * b)^Fintype.card κ := by
  let r := Fintype.card κ
  have ht (σ : Equiv.Perm κ) : |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ (b:ℤ)^r := by
    have hh : |∏ i, M (σ i) i| ≤ (b:ℤ)^r := by
      rw [abs_prod]
      refine le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)) ?_
      rw [prod_const,card_univ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using hh
  have hh : |M.det| ≤ (r.factorial:ℤ) * (b:ℤ)^r := by
    rw [Matrix.det_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ht i)).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
  rw [← Int.natCast_natAbs] at hh
  rw [mul_pow]
  exact le_trans (by exact_mod_cast hh) (Nat.mul_le_mul_right (b^r) (Nat.factorial_le_pow r))

theorem modular_witness {q : ℕ} [Fact q.Prime] (W : Matrix ι κ ℤ)
    (hw : Function.Injective (W.map (Int.castRingHom ℝ)).mulVec)
    {v : κ → ZMod q} (hn : v ≠ 0)
    (hv : W.map (Int.castRingHom (ZMod q)) *ᵥ v = 0)
    {b : ℕ} (hb : ∀ i j, |W i j| ≤ (b:ℤ)) :
    q ≤ (Fintype.card κ * b) ^ Fintype.card κ := by
  obtain ⟨e,he⟩ := full_minor hw
  let D := W.submatrix e id
  have hd : D.det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix D).det ≠ 0 at he
    rw [← RingHom.map_det] at he
    exact fun h => he (by rw [h,map_zero])
  have hq : (q:ℤ) ∣ D.det := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod q) D.det = 0
    rw [RingHom.map_det]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hn,funext fun i => congrFun hv (e i)⟩
  have h := Int.natAbs_le_of_dvd_ne_zero hq hd
  rw [Int.natAbs_natCast] at h
  exact h.trans (bounded_det D fun i j => hb (e i) j)

omit [DecidableEq κ] [Fintype κ] in
theorem prod_entry_bound (A : Sample ι) {R : Matrix ι κ ℤ} (h : ∀ i j, |R i j| ≤ 1)
    (i : ι) (j : κ) : |(intBits A * R) i j| ≤ (Fintype.card ι:ℤ) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℤ)) ?_).trans_eq ?_)
  · intro k _
    rw [intBits,Matrix.of_apply]
    cases A s(i,k) <;> simp [h]
  · simp

omit [Fintype ι] in
theorem injective_col_block {K : Type} [Field K] {R : Matrix ι κ K}
    (e : κ → ι) (h : R.submatrix e id = 1) : Function.Injective R.mulVec := by
  intro v w he
  have h' : R.submatrix e id *ᵥ v = R.submatrix e id *ᵥ w := funext fun i => congrFun he (e i)
  rwa [h,one_mulVec,one_mulVec] at h'

end Bernoulli
