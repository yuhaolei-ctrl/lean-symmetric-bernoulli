module

public import Bernoulli.PointwiseRank
import Mathlib.Tactic.FieldSimp

/-!
# Exact interpolation of bounded integer entries

A coordinatewise function of integer vectors bounded by K lies in a
space of products of degree 2K. We use this for the signs of parities.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule Finset

variable {I : Type} {K : ℕ} {x : I → ℤ} {U : Submodule ℝ (I → ℝ)}

theorem value_indicator (S : Finset ℤ) {a : ℤ} (ha : a ∈ S) (hx : ∀ i, x i ∈ S)
    (hw : realVec x ∈ U) (hu : (1 : I → ℝ) ∈ U) :
    (fun i => if x i = a then (1:ℝ) else 0) ∈ U^(#S-1) := by
  let f := fun j : ℤ => ((a:ℝ)-(j:ℝ))⁻¹ • (realVec x - (j:ℝ) • (1 : I → ℝ))
  have h (j : ℤ) (_ : j ∈ S.erase a) : f j ∈ U :=
    U.smul_mem _ (U.sub_mem hw (U.smul_mem _ hu))
  have he : (∏ j ∈ S.erase a, f j) = fun i => if x i = a then (1:ℝ) else 0 := by
    funext i
    rw [prod_apply]
    by_cases ht : x i = a
    · rw [ite_eq_left ht]
      refine prod_eq_one ?_
      intro j hj
      have hn : (a:ℝ)-(j:ℝ) ≠ 0 := sub_ne_zero.mpr (by
        exact_mod_cast (mem_erase.mp hj).1.symm)
      simp only [f,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,realVec,ht,Pi.one_apply,
        mul_one,inv_mul_cancel₀ hn]
    rw [ite_eq_right ht]
    exact prod_eq_zero (mem_erase.mpr ⟨ht,hx i⟩) (by simp [f,realVec])
  rw [← he,← card_erase_of_mem ha]
  exact prod_mem_space U _ f h

theorem interpolate (g : ℤ → ℝ) (hx : ∀ i, |x i| ≤ (K:ℤ))
    (hw : realVec x ∈ U) : (fun i => g (x i)) ∈ (U ⊔ 1)^(2*K) := by
  let S := Icc (-(K:ℤ)) (K:ℤ)
  have hs : #S-1 = 2*K := by unfold S; rw [Int.card_Icc]; omega
  have ht (i : I) : x i ∈ S := mem_Icc.mpr (abs_le.mp (hx i))
  have he : (fun i => g (x i)) =
      ∑ a ∈ S, g a • (fun i => if x i = a then (1:ℝ) else 0) := by
    funext i
    simp [Finset.sum_apply,ht]
  rw [he,← hs]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
    (value_indicator S ha ht (show realVec x ∈ (U ⊔ 1 : Submodule ℝ (I → ℝ)) from
      (le_sup_left : U ≤ U ⊔ 1) hw) (Submodule.one_le.mp le_sup_right))

/-- Sign character on the field with two elements. -/
def eps (t : F) : ℝ := if t = 0 then 1 else -1

theorem eps_add (s t : F) : eps (s+t) = eps s * eps t := by
  have h (z : F) : z = 0 ∨ z = 1 := by revert z; decide
  rcases h s with rfl|rfl <;> rcases h t with rfl|rfl <;>
    simp [eps,show (1:F)+1 = 0 by decide]

@[simp] theorem eps_zero : eps 0 = 1 := by simp [eps]
@[simp] theorem eps_mul (s : F) : eps s * eps s = 1 := by
  unfold eps
  split <;> norm_num

theorem parity_interpolate {f : I → F} (hf : ∀ i, f i = (x i : F))
    (hx : ∀ i, |x i| ≤ (K:ℤ)) (hw : realVec x ∈ U) :
    (fun i => eps (f i)) ∈ (U ⊔ 1)^(2*K) := by
  have he := interpolate (fun z => eps (z:F)) hx hw
  simpa only [← hf] using he

end Bernoulli.Parity
