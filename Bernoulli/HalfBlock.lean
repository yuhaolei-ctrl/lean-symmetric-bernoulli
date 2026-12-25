module

public import Bernoulli.EvenBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterating on centered integer matrices

The centered block divided by two has no larger real rank. Its mixed
differences are precisely half the old ones.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix

variable {I : Type} {S : Set I}

def EvenOn (M : Matrix I I ℤ) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, (2:ℤ) ∣ mixed M i j k l

def half (M : Matrix I I ℤ) (a : S) : Matrix S S ℤ :=
  Matrix.of fun i j => mixed M i j a a / 2

variable {M : Matrix I I ℤ}

theorem half_entry (h : EvenOn M S) (a i j : S) :
    2 * half M a i j = mixed M i j a a := by
  exact Int.mul_ediv_cancel' (h _ i.property _ j.property _ a.property _ a.property)

theorem mixed_half (h : EvenOn M S) (a i j k l : S) :
    2 * mixed (half M a) i j k l = mixed M i j k l := by
  simp only [mixed,mul_sub,half_entry h]
  ring

variable [Fintype I]

theorem mixed_product {J : Type} (u : J → I) (a : I) (A : Matrix I I ℝ) :
    ∃ D : Matrix J I ℝ, ∀ i j, (D * A * Dᵀ) i j = mixed A (u i) (u j) a a := by
  classical
  let D : Matrix J I ℝ := Matrix.of fun i t =>
    (if t = u i then 1 else 0) - (if t = a then 1 else 0)
  refine ⟨D,?_⟩
  have hh (i : J) (t : I) : (D*A) i t = A (u i) t - A a t := by
    simp [D,Matrix.mul_apply,sub_mul,Finset.sum_sub_distrib]
  intro i j
  rw [Matrix.mul_apply]
  simp only [hh,Matrix.transpose_apply]
  simp [D,mul_sub,Finset.sum_sub_distrib,mixed]
  ring

theorem half_rank [Fintype S] (h : EvenOn M S) (a : S) :
    rankOverReal (half M a) ≤ rankOverReal M := by
  let A := M.map (Int.castRingHom ℝ)
  obtain ⟨D,hD⟩ := mixed_product (fun i : S => i.val) a.val A
  have he : (half M a).map (Int.castRingHom ℝ) = ((1/2:ℝ) • D) * A * Dᵀ := by
    rw [Matrix.smul_mul,Matrix.smul_mul]
    ext i j
    have ht := congrArg (fun z : ℤ => (z:ℝ)) (half_entry h a i j)
    simp only [Int.cast_mul,Int.cast_ofNat,mixed,Int.cast_sub] at ht
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,hD]
    simp only [A,mixed,Matrix.map_apply,Int.coe_castRingHom]
    linarith only [ht]
  rw [rankOverReal,he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Bernoulli.Parity
