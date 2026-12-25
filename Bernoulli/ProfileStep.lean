module

public import Bernoulli.HeadScale
public import Bernoulli.QuotientTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kernel profile under a symmetric extension
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod Real

variable {q : ℕ} [NeZero q] {I J : Type} [Fintype I] [Fintype J]

def nullGroup (q : ℕ) (A : Sample I) := solutions (binary (ZMod q) A)

omit [NeZero q] in
@[simp] theorem mem_nullGroup {A : Sample I} {v : I → ZMod q} :
    v ∈ nullGroup q A ↔ binary (ZMod q) A *ᵥ v = 0 := Iff.rfl

/-- The test vector is chosen using the minor alone, before seeing either
the new row or the new diagonal bit. -/
theorem profile_step (q : ℕ) [NeZero q] (A : Sample I) (j : ℕ) :
    ∃ v ∈ nullGroup q A, addOrderOf v = pivot (nullGroup q A) j ∧
      ∀ (b : Bool) (x : I → Bool), ∃ k, k ∣ pivot (nullGroup q A) j ∧
        walk ((addOrderOf v / k) • v) univ x = 0 ∧
        W (nullGroup q (border A (pack b x))) (j+1) ≤
          W (nullGroup q A) (j+2) + 2 * log k := by
  obtain ⟨v,hv⟩ := (pivot_best (nullGroup q A) j).realized
  rw [← AddSubgroup.addOrderOf_coe] at hv
  refine ⟨v.val,v.property,hv,fun b x => ?_⟩
  have hs : (binary (ZMod q) A)ᵀ = binary (ZMod q) A := by
    ext i l
    exact binary_symm A l i
  have he : binary (ZMod q) (border A (pack b x)) =
      augment (binary (ZMod q) A) (wordVec (ZMod q) x) (pick 1 b) := by
    ext i l
    rcases i with ⟨⟨⟩⟩ | i <;> rcases l with ⟨⟨⟩⟩ | l <;> rfl
  unfold nullGroup
  rw [he]
  simp only [← word_dot]
  exact step (modular_step _ _ _) (border_pairing hs _ _) v.property hv

omit [NeZero q] in
theorem cut_relabel (e : J ≃ I) (A : Sample I) (d : ℕ) (x : I → ZMod q) :
    x ∘ e ∈ cut (nullGroup q (relabel e A)) d ↔ x ∈ cut (nullGroup q A) d := by
  change ((binary (ZMod q) A).submatrix e e *ᵥ (x ∘ e) = 0 ∧ d • (x ∘ e) = 0) ↔
    (binary (ZMod q) A *ᵥ x = 0 ∧ d • x = 0)
  rw [submatrix_mulVec_equiv,Function.comp_assoc,e.self_comp_symm,Function.comp_id]
  have he (z : I → ZMod q) : z ∘ e = 0 ↔ z = 0 := by
    constructor
    · intro h
      funext i
      obtain ⟨l,rfl⟩ := e.surjective i
      exact congrFun h l
    · rintro rfl
      rfl
  exact and_congr (he _) (he (d • x))

omit [NeZero q] in
theorem num_relabel (e : J ≃ I) (A : Sample I) (d : ℕ) :
    num (nullGroup q (relabel e A)) d = num (nullGroup q A) d := by
  symm
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl _))
    (fun x => (cut_relabel e A d x).symm)

theorem profile_relabel (e : J ≃ I) (A : Sample I) (j : ℕ) :
    W (nullGroup q (relabel e A)) j = W (nullGroup q A) j := by
  have h (d : ℕ) : score (nullGroup q (relabel e A)) j d = score (nullGroup q A) j d := by
    rw [score,score,num_relabel]
  apply le_antisymm
  · rw [W,h]
    exact lower _ _ (pivot_best _ _).pos
  · conv_lhs => rw [W,← h]
    exact lower _ _ (pivot_best _ _).pos

end Bernoulli.Profile
