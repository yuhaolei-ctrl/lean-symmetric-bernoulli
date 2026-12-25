module

public import Bernoulli.RankReduction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bounds for all orders and all coranks
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Sum Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {k n : ℕ}

/-- Corank tail with a fixed integral shift on the zero-one sample. -/
noncomputable def realTail (T : Matrix ι ι ℤ) (k : ℕ) : ℝ :=
  prob (fun A => k ≤ defect (bits A + (Int.castRingHom ℝ).mapMatrix T))

theorem realTail_relabel (T : Matrix ι ι ℤ) (e : κ ≃ ι) (k : ℕ) :
    realTail T k = realTail (T.submatrix e e) k := by
  apply prob_equiv (relabel e)
  intro A
  rw [← defect_relabel e]
  rfl

theorem realTail_even (T : Matrix ι ι ℤ) (hn : Fintype.card ι = 2*n) (hk : 100000 ≤ k) :
    realTail T k ≤ (1/2:ℝ)^(4*n*(k/100000)) := by
  by_cases hmax : k ≤ 2*n
  · let e : (Fin n ⊕ Fin n) ≃ ι := Fintype.equivOfCardEq (by simp [hn,two_mul])
    rw [realTail_relabel T e]
    simpa only [realTail,Fintype.card_fin] using real_block_large hk
      (show k ≤ 2*Fintype.card (Fin n) by simpa using hmax) (T.submatrix e e)
  have he : realTail T k = 0 := by
    apply prob_of_empty
    intro A hA
    exact hmax (hA.trans ((defect_le _).trans hn.le))
  rw [he]
  positivity

theorem realTail_delete (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ) (k : ℕ) :
    realTail T (k+1) ≤ realTail (unborder T) k := by
  let P := fun A : Sample ι => k ≤ defect (bits A + (Int.castRingHom ℝ).mapMatrix (unborder T))
  refine le_trans ?_ (prob_fst (Ω' := Unit ⊕ ι → Bool) P).le
  rw [← prob_equiv (borderEquiv ι) (P := fun A => P (core A)) (fun _ => Iff.rfl)]
  apply prob_mono
  intro A hA
  let D := bits A + (Int.castRingHom ℝ).mapMatrix T
  change k + 1 ≤ defect D at hA
  change k ≤ defect (D.submatrix inr inr)
  have hr := D.rank_submatrix_le (inr : ι → Unit ⊕ ι) (inr : ι → Unit ⊕ ι)
  have h1 := rank_defect D
  have h2 := rank_defect (D.submatrix (inr : ι → Unit ⊕ ι) (inr : ι → Unit ⊕ ι))
  rw [Fintype.card_sum,Fintype.card_unit] at h1
  omega

theorem realTail_large (T : Matrix ι ι ℤ) (k : ℕ) :
    realTail T k ≤ (1/2:ℝ)^(Fintype.card ι*(k/200000)) := by
  by_cases hk : 200000 ≤ k
  · let a := Fintype.card ι / 2
    by_cases he : Fintype.card ι = 2*a
    · refine (realTail_even T he (by omega : 100000 ≤ k)).trans ?_
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      exact Nat.mul_le_mul (by omega) (by omega)
    have ho : Fintype.card ι = 2*a+1 := by unfold a at *; omega
    let e : Unit ⊕ Fin (2*a) ≃ ι := Fintype.equivOfCardEq (by simp [ho,add_comm])
    by_cases ha : a = 0
    · have hz : realTail T k = 0 := by
        apply prob_of_empty
        intro A hA
        have hle : k ≤ Fintype.card ι := hA.trans (defect_le _)
        omega
      rw [hz]; positivity
    rw [realTail_relabel T e,show k = k-1+1 by omega]
    refine ((realTail_delete _ _).trans (realTail_even _ (Fintype.card_fin (2*a))
      (by omega : 100000 ≤ k-1))).trans ?_
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [show k / 200000 = 0 by omega,mul_zero,pow_zero]
  exact prob_le_one _

theorem realTail_exp :
    ∀ᶠ n : ℕ in atTop, ∀ T : Matrix (Fin n) (Fin n) ℤ, Tᵀ = T →
      ∀ k : ℕ, realTail T k ≤ (1/2:ℝ)^(n*k/1152921504606846976) := by
  filter_upwards [shifted_singular_exp] with n hn T hs k
  rcases k.eq_zero_or_pos with he|hp
  · rw [he,mul_zero,Nat.zero_div,pow_zero]
    exact prob_le_one _
  by_cases hk : k < 200000
  · refine le_trans ?_ ((hn T hs).trans ?_)
    · apply prob_mono
      intro A hA
      have h := defect_pos.mp (hp.trans_le hA)
      rw [← cast_bits,← map_add,← RingHom.map_det] at h
      exact Int.cast_eq_zero.mp h
    · apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      have he := Nat.mul_le_mul_left n hk.le
      omega
  refine (realTail_large T k).trans ?_
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left n (show k ≤ k/200000 * 400000 by omega)
  rw [← mul_assoc] at h1
  omega

end Bernoulli
