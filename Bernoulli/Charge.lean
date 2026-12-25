module

public import Bernoulli.InnerCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summation at fixed selected positions

Reduction modulo q is injective on a short enough integer interval.
Hence the two kernel vectors over the prime field determine the
coefficients on the enlarged sets. All other coefficients are charged
to the outside row tests.
-/

@[expose] public section

namespace Bernoulli

open Finset

theorem cast_inj_box {q M : ℕ} (hq : 2*M < q) {a b : ℤ} (ha : a ∈ box M) (hb : b ∈ box M)
    (he : (a : ZMod q) = (b : ZMod q)) : a = b := by
  by_contra hn
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have h := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))) ((dvd_abs _ _).mpr he)
  rw [mem_box,abs_le] at ha hb
  have hl : |b-a| < (q:ℤ) := abs_lt.mpr (by omega)
  exact (not_lt.mpr h) hl

variable {ι : Type} [DecidableEq ι] {I J L R : Finset ι} {q M : ℕ}

theorem fixed_address (e : I ≃ J) (hq : 2*M < q) {v w : ι → ℤ}
    (hv : ∀ i, v i ∈ box M) (hw : ∀ i, w i ∈ box M)
    (he : seedAddress q e v = seedAddress q e w) :
    ∀ i ∈ I ∪ J, v i = w i := by
  intro i hi
  apply cast_inj_box hq (hv i) (hw i)
  rcases mem_union.mp hi with hi|hi
  · exact congrFun (congrArg Prod.fst he) ⟨i,hi⟩
  · have h := congrFun (congrArg Prod.snd he) (e.symm ⟨i,hi⟩)
    simpa only [seedAddress,Equiv.apply_symm_apply] using h

variable [Fintype ι] [Fact q.Prime]

theorem charge_fiber (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (e : I ≃ J) (hd : Disjoint I J) (hl : L ⊆ I) (hr : R ⊆ J)
    (hq : 2*M < q) (p : Address q I) (ha : ∀ v ∈ V, seedAddress q e v = p)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M) (hs : ∀ v ∈ V, Selected L R v)
    (h0 : ∀ v ∈ V, ∃ i ∉ I ∪ J, v i ≠ 0) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (1/1024:ℝ)^#((I ∪ J)ᶜ) * addressCost p := by
  have hc : 0 ≤ addressCost p := prob_nonneg _
  rcases V.eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,sum_empty]
    positivity
  have he (v) (hv : v ∈ V) (v') (hv' : v' ∈ V) :=
    fixed_address e hq (hu _ hv) (hu _ hv') ((ha _ hv).trans (ha _ hv').symm)
  have hsub : L ∪ R ⊆ I ∪ J := union_subset_union hl hr
  have hs' (v) (hv : v ∈ V) (i) (hi : i ∉ I ∪ J) :=
    hs v hv i (mt (@hsub i) hi)
  calc
    _ ≤ ∑ _v ∈ V, (rowBound w L R)^#((I ∪ J)ᶜ) * addressCost p := by
      apply sum_le_sum
      intro v hv
      rw [← ha v hv,← same_rowBound (I := L) (J := R) (v := v) (w := w)
        (fun i hi => he v hv w hw i (hsub hi))]
      exact seeded_equations q e hd hl hr v (z v)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,rowBound]
      apply mul_le_mul_of_nonneg_right _ hc
      rcases le_total (collision (walk w L)) (collision (walk w R)) with h|h
      · rw [max_eq_right h]
        exact fiber_alphabet V _ (zero_box _) (hr.trans subset_union_right) hu he
          (fun v hv i hi => (hs' v hv i hi).2) hw (h0 w hw)
      · rw [max_eq_left h]
        exact fiber_alphabet V _ (zero_box _) (hl.trans subset_union_left) hu he
          (fun v hv i hi => (hs' v hv i hi).1) hw (h0 w hw)

theorem charge_selection {m l : ℕ} (h : FieldRange q m) (hn : 2*l ≤ Fintype.card ι)
    (hk : 40000*m ≤ l) (hq : 2*M < q)
    (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (hd : Disjoint L R) (hl : #L ≤ l) (hr : #R ≤ l)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ box M) (hs : ∀ v ∈ V, Selected L R v)
    (h0 : ∀ v ∈ V, Outside (2*l) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (1/1024:ℝ)^(Fintype.card ι-2*l) * (2 * 4^l) := by
  classical
  obtain ⟨I,J,hL,hR,hIJ,hi,hj⟩ := pad_disjoint hn hd hl hr
  have hsize : #(I ∪ J) = 2*l := by rw [card_union_of_disjoint hIJ,hi,hj,two_mul]
  have hsize' : Fintype.card I = l := (Fintype.card_coe I).trans hi
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [hi,hj])
  rw [← sum_fiberwise V (seedAddress q e)]
  calc
    _ ≤ ∑ p : Address q I, (1/1024:ℝ)^#((I ∪ J)ᶜ) * addressCost p := by
      apply sum_le_sum
      intro p _
      refine charge_fiber _ z e hIJ hL hR hq p (fun _ hv => (mem_filter.mp hv).2)
        (fun _ hv => hu _ (mem_filter.mp hv).1) (fun _ hv => hs _ (mem_filter.mp hv).1) ?_
      exact fun _ hv => h0 _ (mem_filter.mp hv).1 _ hsize.le
    _ ≤ _ := by
      rw [← mul_sum,card_compl,hsize]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he := both_sum_bound (ι := I) h (hk.trans hsize'.ge)
      rw [hsize'] at he
      exact he

end Bernoulli
