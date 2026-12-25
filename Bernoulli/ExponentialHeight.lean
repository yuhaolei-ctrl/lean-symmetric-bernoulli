module

public import Bernoulli.Charge
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential height in the integer atom sum

The cost of the selected entries is now paid for by the independent
matrix moment. This replaces a quadratic restriction on the logarithm
of the height with a linear restriction.
-/

@[expose] public section

namespace Bernoulli

open Finset Filter Topology

theorem field_exists {m : ℕ} (hm : 0 < m) :
    ∃ q : ℕ, q.Prime ∧ FieldRange q m ∧ 2*2^m < q := by
  obtain ⟨q,hq,hi,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(4*m)) (by positivity)
  refine ⟨q,hq,⟨hm,hi.le,hu.trans ?_⟩,lt_of_le_of_lt ?_ hi⟩
  · rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem charged_sum {ι : Type} [Fintype ι] [DecidableEq ι] {q m M k : ℕ}
    [Fact q.Prime] (h : FieldRange q m) (hn : 2*k ≤ Fintype.card ι) (hk : 40000*m ≤ k)
    (hq : 2*M < q) (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M) (hc : ∀ v ∈ V, rate^k < collision (walk v univ))
    (h0 : ∀ v ∈ V, Outside (2*k) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (4:ℝ)^Fintype.card ι * ((1/1024:ℝ)^(Fintype.card ι-2*k) * (2 * 4^k)) := by
  classical
  let R := fun (p : Finset ι × Finset ι) (v : ι → ℤ) =>
    #p.1 < k ∧ #p.2 < k ∧ Disjoint p.1 p.2 ∧ Selected p.1 p.2 v
  have hcount : (#(univ : Finset (Finset ι × Finset ι)):ℝ) = 4^Fintype.card ι := by
    rw [card_univ, Fintype.card_prod, Fintype.card_finset, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [← hcount]
  refine sum_cover_le V univ _ R _ (fun _ => prob_nonneg _) ?_ ?_
  · intro v hv
    obtain ⟨I,J,hi,hj,hd,hs⟩ := select_two v (hc v hv)
    exact ⟨(I,J),mem_univ _,hi,hj,hd,hs⟩
  rintro ⟨I,J⟩ _
  by_cases e : #I < k ∧ #J < k ∧ Disjoint I J
  · exact charge_selection h hn hk hq _ z e.2.2 e.1.le e.2.1.le
      (fun _ hv => hu _ (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).2.2.2.2)
      (fun _ hv => h0 _ (mem_filter.mp hv).1)
  · have hx : V.filter (R (I,J)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨h1,h2,h3,_⟩ := (mem_filter.mp hv).2
      exact e ⟨h1,h2,h3⟩
    rw [hx,sum_empty]
    positivity

theorem charged_cost {k n : ℕ} (hk : 0 < k) (hn : 4*k ≤ n) :
    (4:ℝ)^n * ((1/1024:ℝ)^(n-2*k) * (2 * 4^k)) ≤ (1/4:ℝ)^n := by
  have h1 : (1/1024:ℝ)^(n-2*k) ≤ (1/32:ℝ)^n := by
    rw [show (1/1024:ℝ) = (1/32)^2 by norm_num,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : 2 * (4:ℝ)^k ≤ 2^n := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ (4:ℝ)^n)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  norm_num

/-- Arbitrary integer targets, with a height bound of 2^m. -/
theorem exponential_atom_sum {n m : ℕ} (hm : 0 < m) (hn : 2 * seedSize m ≤ n/128)
    (hu : n ≤ 2^m) (V : Finset (Fin n → ℤ)) (z : (Fin n → ℤ) → Fin n → ℤ)
    (hb : ∀ v ∈ V, ∀ i, |v i| ≤ ((2^m:ℕ):ℤ))
    (hs : ∀ v ∈ V, n/128 < #(supp (realVec v))) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤ (1/4 : ℝ)^n := by
  obtain ⟨q,hq,h,hM⟩ := field_exists hm
  have : Fact q.Prime := ⟨hq⟩
  have hk : 40000*m ≤ seedSize m := by unfold seedSize batch; omega
  have he := charged_sum h (by rw [Fintype.card_fin]; omega) hk hM V z
    (fun v hv i => mem_box.mpr (hb v hv i))
    (fun v hv => collision_box hu (fun i => mem_box.mpr (hb v hv i)))
    (fun v hv => outside_of_supp (lt_of_le_of_lt hn (hs v hv)))
  rw [Fintype.card_fin] at he
  exact he.trans (charged_cost (by omega) (by omega))

/-- Number of bits of height in the improved estimate. -/
def linearBits (n : ℕ) := n / 68719476736

/-- The improved absolute coordinate cutoff. -/
def exponentialHeight (n : ℕ) := 2 ^ linearBits n

theorem linearBits_tendsto : Tendsto linearBits atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (68719476736*b)] with n hn
  unfold linearBits
  omega

theorem exponential_parameters :
    ∀ᶠ n in atTop, 0 < linearBits n ∧ 2 * seedSize (linearBits n) ≤ n/128 ∧
      n ≤ exponentialHeight n := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (137438953472:ℝ)
  rw [mul_zero] at ht
  have he : ∀ᶠ m : ℕ in atTop, 137438953472 * m ≤ 2^m := by
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with m hm
    rw [pow_one,div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,div_lt_iff₀ (by positivity),
      one_mul] at hm
    exact_mod_cast hm.le
  filter_upwards [linearBits_tendsto.eventually he,
    linearBits_tendsto.eventually (eventually_ge_atTop 1)] with n hpow hmin
  unfold exponentialHeight
  refine ⟨hmin,?_,le_trans ?_ hpow⟩
  · unfold seedSize batch linearBits at *
    omega
  · unfold linearBits at *
    omega

theorem exponential_kernel_bound {n m : ℕ} (hm : 0 < m) (hl : 2 * seedSize m ≤ n/128)
    (hu : n ≤ 2^m) :
    prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧ LowKernel (2^m) B) ≤
      (9/20 : ℝ)^n + (1/4 : ℝ)^n := by
  classical
  let V := (Fintype.piFinset (fun _ : Fin n => box (2^m))).filter
    (fun v => n/128 < #(supp (realVec v)))
  let P := fun v : Fin n → ℤ => Equations v 0
  have h : prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧ LowKernel (2^m) B) ≤
      prob (fun B => Sparse (n/128) B ∨ ∃ v ∈ V, P v B) := by
    apply prob_mono
    rintro B ⟨ht,v,hne,hb,hv⟩
    by_cases hs : n/128 < #(supp (realVec v))
    · right
      exact ⟨v,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => mem_box.mpr (hb i)),hs⟩,(int_mem_nullSpace_iff v B).mp hv⟩
    · exact Or.inl ⟨ht,realVec v,hv,realVec_ne_zero hne,not_lt.mp hs⟩
  refine (h.trans (prob_or_le _ _)).trans (add_le_add (sparse_exp n)
    ((prob_union_le_sum V P).trans ?_))
  exact exponential_atom_sum hm hl hu V (fun _ => 0)
    (fun v hv i => mem_box.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i))
    (fun _ hv => (mem_filter.mp hv).2)

/-- Kernel vectors up to exponential height are negligible at the main scale. -/
theorem low_kernel_linear :
    ∀ᶠ n in atTop, prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧
      LowKernel (exponentialHeight n) B) ≤ (9/20 : ℝ)^n + (1/4 : ℝ)^n :=
  exponential_parameters.mono fun _ h => exponential_kernel_bound h.1 h.2.1 h.2.2

end Bernoulli
