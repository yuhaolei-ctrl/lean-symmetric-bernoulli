module

public import Bernoulli.IsotropicRank

/-!
# Choosing a short tuple that certifies a lower bound on rank
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I : Type} [Fintype I] {L U : Grid I} {H t : ℕ}

theorem smallSpan_rank (h : Generated L H) : finrank ℤ L ≤ finrank ℝ (smallSpan L H) := by
  have ha (x : I → ℤ) (hx : x ∈ L) : realVec x ∈ smallSpan L H := by
    have hz := h hx
    clear hx
    induction hz using Submodule.span_induction with
    | mem y hy => exact subset_span ⟨y,hy.1,hy.2,rfl⟩
    | zero => rw [realVec_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [realVec_add]; exact Submodule.add_mem _ hv hw
    | smul a v _ hv => rw [realVec_smul]; exact Submodule.smul_mem _ _ hv
  refine (realFrame_rank L).symm.le.trans ?_
  rw [rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ha _ (finBasis ℤ L i).property

theorem tuple_rank {x : Fin t → I → ℤ} (hu : ∀ i, x i ∈ U)
    (hi : LinearIndependent ℝ (realVec ∘ x)) : t ≤ finrank ℤ U := by
  have hh : span ℝ (Set.range (realVec ∘ x)) ≤ LinearMap.range (realFrame U).mulVecLin := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact real_expansion (finBasis ℤ U) (hu j)
  have he := Submodule.finrank_mono hh
  rw [finrank_span_eq_card hi,Fintype.card_fin] at he
  exact he.trans (realFrame_rank U).le

theorem tuple_exists (h : Generated L H) (ht : t ≤ finrank ℤ L) :
    ∃ x : Fin t → I → ℤ, (∀ j, x j ∈ L) ∧ (∀ j i, |x j i| ≤ (H:ℤ)) ∧
      LinearIndependent ℝ (realVec ∘ x) := by
  obtain ⟨f,hf,_,hi⟩ := exists_fun_fin_finrank_span_eq ℝ
    {v | ∃ z ∈ L, (∀ i, |z i| ≤ (H:ℤ)) ∧ realVec z = v}
  let e := Fin.castLEEmb (ht.trans (smallSpan_rank h))
  choose v hv hb he using fun j => (show ∃ z ∈ L, (∀ i, |z i| ≤ (H:ℤ)) ∧
    realVec z = f (e j) from hf (e j))
  refine ⟨v,hv,hb,?_⟩
  rw [show realVec ∘ v = f ∘ e from funext he]
  exact hi.comp e e.injective

end Bernoulli.Parity
