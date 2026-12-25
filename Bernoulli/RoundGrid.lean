module

public import Bernoulli.GramMinors
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short coset representatives by rounding a real expansion
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule Finset

variable {D I : Type} {L : Grid D} {K : ℕ}

def smallSpan (L : Grid D) (K : ℕ) : Submodule ℝ (D → ℝ) :=
  span ℝ {v | ∃ z ∈ L, (∀ i, |z i| ≤ (K:ℤ)) ∧ realVec z = v}

theorem rounded_error {v : I → D → ℤ} (hv : ∀ j i, |v j i| ≤ (K:ℤ))
    [Fintype I] (w : D → ℤ) (c : I → ℝ) (h : ∑ j, c j • realVec (v j) = realVec w) (i : D) :
    |(w - ∑ j, ⌊c j⌋ • v j) i| ≤ (Fintype.card I:ℤ) * K := by
  have he := congrFun h i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,realVec] at he
  have hb (j : I) : |(c j - ⌊c j⌋) * (v j i:ℝ)| ≤ (K:ℝ) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ c j - ⌊c j⌋ from Int.fract_nonneg (c j))]
    have h1 : |(v j i:ℝ)| ≤ (K:ℝ) := by exact_mod_cast hv j i
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one (c j)).le).trans h1
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun j _ => hb j))
  simp only [sub_mul,sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul] at ht
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact_mod_cast ht

variable [Fintype D]

theorem short_shift (h : smallSpan L K = ⊤) (w : D → ℤ) :
    ∃ z ∈ L, ∀ i, |(w-z) i| ≤ ((Fintype.card D * K:ℕ):ℤ) := by
  classical
  unfold smallSpan at h
  obtain ⟨f,hf,hs,hi⟩ := exists_fun_fin_finrank_span_eq ℝ
    {v | ∃ z ∈ L, (∀ i, |z i| ≤ (K:ℤ)) ∧ realVec z = v}
  let b := Basis.mk hi (ge_of_eq (hs.trans h))
  have hp (j) : ∃ z ∈ L, (∀ i, |z i| ≤ (K:ℤ)) ∧ realVec z = b j := by
    simpa only [b,Basis.coe_mk,Set.mem_ofPred_eq] using hf j
  choose v hv hk he using hp
  let c := b.equivFun (realVec w)
  refine ⟨∑ j, ⌊c j⌋ • v j,Submodule.sum_mem _ fun j _ => L.smul_mem _ (hv j),?_⟩
  have hh : ∑ j, c j • realVec (v j) = realVec w := by
    simp only [he]
    exact b.sum_equivFun _
  have hb := hi.fintype_card_le_finrank
  rw [finrank_pi] at hb
  intro i
  refine (rounded_error hk w c hh i).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)

theorem coset_bound (h : smallSpan L K = ⊤) :
    ∃ v : ((D → ℤ) ⧸ L) → D → ℤ, Reps L v (Fintype.card D * K) := by
  classical
  have hd (q : (D → ℤ) ⧸ L) : ∃ z, L.mkQ z = q ∧
      ∀ i, |z i| ≤ ((Fintype.card D * K:ℕ):ℤ) := by
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective L q
    obtain ⟨z,hz,ht⟩ := short_shift h w
    exact ⟨w-z,(Submodule.Quotient.eq L).mpr (by rw [sub_right_comm,sub_self,zero_sub]
                                                 exact L.neg_mem hz),ht⟩
  choose v hv hh using hd
  refine ⟨v,hh,?_⟩
  intro q r he
  exact (hv q).symm.trans (((Submodule.Quotient.eq L).mpr he).trans (hv r))

end Bernoulli.Parity
