module

public import Bernoulli.KeyCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summation over the two rounds of selected coordinates
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b m k n l u : ℕ}

def kept (m b : ℕ) := seedSize m + 4*4^b*b

theorem key_sum {q M : ℕ} [Fact q.Prime] (h : FieldRange q m) (hn : 2*kept m b ≤ Fintype.card ι) (hk : 40000*m ≤ kept m b)
    (hq : 2*M < q) (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M) (hc : ∀ v ∈ V, rate^(seedSize m) < collision (walk v univ))
    (h0 : ∀ v ∈ V, Outside (2*kept m b) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (16:ℝ)^Fintype.card ι * ((4/2^b:ℝ)^(Fintype.card ι-2*kept m b) * (2 * 4^(kept m b))) := by
  classical
  let R := fun (p : Key ι × Key ι) (v : ι → ℤ) =>
    Fits (kept m b) p.1 ∧ Fits (kept m b) p.2 ∧ Disjoint p.1.2 p.2.2 ∧ Pair b p.1 p.2 v
  have hcount : (#(univ : Finset (Key ι × Key ι)):ℝ) = 16^Fintype.card ι := by
    simp only [Key, card_univ, Fintype.card_prod, Fintype.card_finset, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [← hcount]
  refine sum_cover_le V univ _ R _ (fun _ => prob_nonneg _) ?_ ?_
  · intro v hv
    obtain ⟨I,J,hi,hj,hd,hs⟩ := keys v (hc v hv) b
    exact ⟨(I,J),mem_univ _,hi,hj,hd,hs⟩
  rintro ⟨I,J⟩ _
  by_cases e : Fits (kept m b) I ∧ Fits (kept m b) J ∧ Disjoint I.2 J.2
  · exact key_selection h hn hk hq _ z e.2.2 e.1 e.2.1
      (fun _ hv => hu _ (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).2.2.2.2)
      (fun _ hv => h0 _ (mem_filter.mp hv).1)
  · have hx : V.filter (R (I,J)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨h1,h2,h3,_⟩ := (mem_filter.mp hv).2
      exact e ⟨h1,h2,h3⟩
    rw [hx,sum_empty]
    positivity



theorem key_cost (hn : 1 ≤ n) (hk : 2*k ≤ n) (hb : 2*k*b ≤ n) :
    (16:ℝ)^n * ((4/2^b:ℝ)^(n-2*k) * (2 * 4^k)) ≤ (512 / 2^b)^n := by
  have h1 : (4/2^b:ℝ)^(n-2*k) ≤ (8/2^b:ℝ)^n := by
    rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (2^b:ℝ)^n = ((2:ℝ)^b)^(n-2*k)*2^(2*k*b) := by
      rw [← pow_mul,← pow_mul,← pow_add, mul_comm (2*k) b,← mul_add,Nat.sub_add_cancel hk]
    rw [h2,mul_left_comm _ _ ((2:ℝ)^_),mul_comm (((2:ℝ)^b)^_) _, mul_comm ((4:ℝ)^(n-2*k)) _]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (8:ℝ) = 2*4 by norm_num,mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hb)
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity) (by positivity)
  have h2 : 2 * (4:ℝ)^k ≤ 4^n := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ (16:ℝ)^n)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  ring

end Bernoulli.Arc
