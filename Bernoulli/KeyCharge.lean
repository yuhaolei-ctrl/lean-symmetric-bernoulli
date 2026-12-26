module

public import Bernoulli.KeySize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the refined row bound over one recorded key pair
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b m k n l u : ℕ}

variable {q M : ℕ} [Fact q.Prime] {I J : Finset ι} {L R : Key ι}


theorem key_fiber (hL : L.1 ⊆ L.2) (hR : R.1 ⊆ R.2) (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (e : I ≃ J) (hd : Disjoint I J) (hl : L.2 ⊆ I) (hr : R.2 ⊆ J)
    (hq : 2*M < q) (p : Address q I) (ha : ∀ v ∈ V, seedAddress q e v = p)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M) (hs : ∀ v ∈ V, Pair b L R v)
    (h0 : ∀ v ∈ V, ∃ i ∉ I ∪ J, v i ≠ 0) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (4/2^b:ℝ)^#((I ∪ J)ᶜ) * addressCost p := by
  have hc : 0 ≤ addressCost p := prob_nonneg _
  rcases V.eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,sum_empty]
    positivity
  have he (v) (hv : v ∈ V) (v') (hv' : v' ∈ V) :=
    fixed_address e hq (hu _ hv) (hu _ hv') ((ha _ hv).trans (ha _ hv').symm)
  have hsub : L.2 ∪ R.2 ⊆ I ∪ J := union_subset_union hl hr
  have hs' (v) (hv : v ∈ V) (i) (hi : i ∉ I ∪ J) :=
    hs v hv i (mt (@hsub i) hi)
  calc
    _ ≤ ∑ _v ∈ V, (rowBound w L.2 R.2)^#((I ∪ J)ᶜ) * addressCost p := by
      apply sum_le_sum
      intro v hv
      rw [← ha v hv,← same_rowBound (I := L.2) (J := R.2) (v := v) (w := w)
        (fun i hi => he v hv w hw i (hsub hi))]
      exact seeded_equations q e hd hl hr v (z v)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,rowBound]
      apply mul_le_mul_of_nonneg_right _ hc
      rcases le_total (collision (walk w L.2)) (collision (walk w R.2)) with h|h
      · rw [max_eq_right h]
        exact fiber V _ hR (hr.trans subset_union_right) hu he
          (fun v hv i hi => (hs' v hv i hi).2) hw (h0 w hw)
      · rw [max_eq_left h]
        exact fiber V _ hL (hl.trans subset_union_left) hu he
          (fun v hv i hi => (hs' v hv i hi).1) hw (h0 w hw)

theorem key_selection {m l : ℕ} (h : FieldRange q m) (hn : 2*l ≤ Fintype.card ι)
    (hk : 40000*m ≤ l) (hq : 2*M < q)
    (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (hd : Disjoint L.2 R.2) (hl : Fits l L) (hr : Fits l R)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M) (hs : ∀ v ∈ V, Pair b L R v)
    (h0 : ∀ v ∈ V, Outside (2*l) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (4/2^b:ℝ)^(Fintype.card ι-2*l) * (2 * 4^l) := by
  classical
  obtain ⟨I,J,hL,hR,hIJ,hi,hj⟩ := pad_disjoint hn hd hl.2 hr.2
  have hsize : #(I ∪ J) = 2*l := by rw [card_union_of_disjoint hIJ,hi,hj,two_mul]
  have hsize' : Fintype.card I = l := (Fintype.card_coe I).trans hi
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [hi,hj])
  rw [← sum_fiberwise V (seedAddress q e)]
  calc
    _ ≤ ∑ p : Address q I, (4/2^b:ℝ)^#((I ∪ J)ᶜ) * addressCost p := by
      apply sum_le_sum
      intro p _
      refine key_fiber hl.1 hr.1 _ z e hIJ hL hR hq p (fun _ hv => (mem_filter.mp hv).2)
        (fun _ hv => hu _ (mem_filter.mp hv).1) (fun _ hv => hs _ (mem_filter.mp hv).1) ?_
      exact fun _ hv => h0 _ (mem_filter.mp hv).1 _ hsize.le
    _ ≤ _ := by
      rw [← mul_sum,card_compl,hsize]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he := both_sum_bound (ι := I) h (hk.trans hsize'.ge)
      rw [hsize'] at he
      exact he

end Bernoulli.Arc
