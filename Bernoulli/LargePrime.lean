module

public import Bernoulli.Dictionary
import Mathlib.Tactic.Positivity

/-!
# Multiple locations where a cofactor contains a large prime square
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {n : ℕ}

theorem intBits_det_le (B : Sample (Fin n)) : (intBits B).det.natAbs ≤ n.factorial := by
  have hb (i j : Fin n) : |intBits B i j| ≤ 1 := by
    rw [intBits,Matrix.of_apply]
    cases B s(i,j) <;> simp
  have ht (σ : Equiv.Perm (Fin n)) : |Equiv.Perm.sign σ • ∏ i, intBits B (σ i) i| ≤ 1 := by
    have hh : |∏ i, intBits B (σ i) i| ≤ 1 := by
      rw [abs_prod]
      refine le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb (σ i) i)) ?_
      simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using hh
  have h : |(intBits B).det| ≤ (n.factorial:ℤ) := by
    rw [Matrix.det_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ht i)).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem unusual_prime {z : ℤ} (hz : z ∉ dictionary n) (hl : z.natAbs ≤ n.factorial) :
    ∃ q : ℕ, roughStart n ≤ q ∧ q.Prime ∧ (q:ℤ) ∣ z := by
  have hs : z.natAbs ∉ Nat.smoothNumbers (roughStart n) := by
    intro he
    have hn : (1:ℤ) ≤ ((2^dictBits n:ℕ):ℤ) := by exact_mod_cast
      (show 1 ≤ (2:ℕ)^dictBits n from Nat.one_le_pow _ _ (by decide))
    by_cases h : 0 ≤ z
    · have := dictionary_mem (b := 1) (by simpa using hn) hl he
      rw [one_mul,Int.natCast_natAbs,abs_of_nonneg h] at this
      exact hz this
    · have := dictionary_mem (b := -1) (by simpa using hn) hl he
      rw [neg_one_mul,Int.natCast_natAbs,abs_of_neg (not_le.mp h),neg_neg] at this
      exact hz this
  rw [Nat.mem_smoothNumbers'] at hs
  push Not at hs
  obtain ⟨q,hq,hd,h⟩ := hs
  exact ⟨q,h,hq,Int.natCast_dvd.mpr hd⟩

def LargePrime (B : Sample (Fin n)) : Prop :=
  (intBits B).det ≠ 0 ∧ ∃ q : ℕ, roughStart (n+1) ≤ q ∧ q.Prime ∧ (q:ℤ)^2 ∣ (intBits B).det

def LargeFresh (B : Sample (Fin n)) (x : Fin n → Bool) : Prop :=
  Fresh B x ∧ LargePrime B

theorem fitsAt_large (A : Sample (Fin (n+1))) (i : Fin (n+1)) :
    FitsAt LargeFresh i A ↔ FitsAt Fresh i A ∧ LargePrime (minorAt i A) := by
  simp only [FitsAt,FitsFirst,Fits,LargeFresh,minorAt]
  tauto

theorem unusual_large {A : Sample (Fin (n+1))} {u : Fin (n+1) → ℤ}
    (he : Exceptional A) (hc : corank A = 1) (hu : Generator A u) {i : Fin (n+1)}
    (hi : i ∈ unusual u) : FitsAt LargeFresh i A := by
  have hn : u i ≠ 0 := fun h => mem_unusual.mp hi (h.symm ▸ dictionary_zero _)
  have hv : realVec u i ≠ 0 := Int.cast_ne_zero.mpr hn
  have hw : realVec u ≠ 0 := fun h => hv (congrFun h i)
  have hf := (fitsAt_fresh_iff he hc hu.2.1 hw i).mpr (mem_supp.mpr hv)
  have hd : (intBits (minorAt i A)).det ≠ 0 := int_det_ne hf.1
  have hm := minor_square hu he.1 i
  have hx : (u i).natAbs ≤ (n+1).factorial := by
    have hl := Int.natAbs_le_of_dvd_ne_zero ((dvd_pow_self (u i) (by decide : 2 ≠ 0)).trans hm) hd
    exact hl.trans ((intBits_det_le _).trans (Nat.factorial_le (by omega)))
  obtain ⟨q,hq,hp,hdv⟩ := unusual_prime (mem_unusual.mp hi) hx
  exact (fitsAt_large A i).mpr ⟨hf,hd,q,hq,hp,(pow_dvd_pow_of_dvd hdv 2).trans hm⟩

end Bernoulli
