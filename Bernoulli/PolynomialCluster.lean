module

public import Bernoulli.RankTwoTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection bins for all inverse images of norm at most the dimension
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

open Module Submodule
variable {P Q : Matrix I I ℝ} {L : Parity.Grid I} {B : Sample (Fin n)}

open Bulk
variable {x : J → Fin n → Bool} {r : ℕ} {T : ℝ}

section

variable {D : Type} [Fintype D] [DecidableEq D] {Q : Matrix I D ℝ}

omit [DecidableEq I] in
theorem code_large (hQ : Qᵀ * Q = 1) {x : I → ℝ} (hx : energy x ≤ (n:ℝ)^2) (i : D) :
    |code Q n x i| ≤ ((2*n^2+1:ℕ):ℤ) := by
  have h1 : ((Qᵀ *ᵥ x) i)^2 ≤ (n:ℝ)^2 :=
    le_trans (single_le_sum (f := fun j => ((Qᵀ *ᵥ x) j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)) ((projected_energy hQ x).trans hx)
  have h3 : |(Qᵀ *ᵥ x) i| ≤ 2*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [h1,sq_nonneg (n:ℝ)]
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 (Nat.cast_nonneg (α := ℝ) n)
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp h3).2 (Nat.cast_nonneg (α := ℝ) n)
  have ht : |(code Q n x i:ℝ)| ≤ 2*(n:ℝ)^2+1 := by
    unfold code
    rw [abs_le]
    exact ⟨by linarith only [h4,Int.lt_floor_add_one ((n:ℝ)*(Qᵀ *ᵥ x) i)],
      by linarith only [h5,Int.floor_le ((n:ℝ)*(Qᵀ *ᵥ x) i)]⟩
  exact_mod_cast ht

end

variable [Finite J] [Nonempty J]

theorem large_cluster (_hn : 0 < n) (hB : ¬BitSingular B) (h : ¬ManySmall T r B) (ht : T ≤ (n:ℝ)^2)
    (hx : ∀ i, energy (solveCol B (x i)) ≤ (n:ℝ)^2) :
    ∃ S : Set J, S.Nonempty ∧
      totalLog J ≤ sizeLog S + r * Real.log (2*((2*n^2+1:ℕ):ℝ)+1) ∧
      ∀ i ∈ S, ∀ j ∈ S, T * energy (solveCol B (x i) - solveCol B (x j)) ≤ 22*n := by
  obtain ⟨U,hu,he⟩ := expansion h
  obtain ⟨Q,hQ,_,hs⟩ := isometry U
  let f := fun i => code Q n (solveCol B (x i))
  obtain ⟨S,hS,hc,hl⟩ := log_fiber f
  have hb : ∀ i j, |f i j| ≤ ((2*n^2+1:ℕ):ℤ) := by
    intro i
    exact code_large hQ (hx i)
  have h1 := basic_choices f hb
  rw [Fintype.card_fin] at h1
  have hm := U.finrank_le
  rw [finrank_pi,Fintype.card_fin] at hm
  refine ⟨S,hS,hl.trans (add_le_add le_rfl (h1.trans ?_)),?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu.le)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
  intro i hi j hj
  obtain ⟨z,hz,hz'⟩ := residual_close hQ hs (hc i hi j hj)
  rw [Fintype.card_fin] at hz'
  exact near_image hB (hz'.trans (Nat.cast_le.mpr hm)) (he z hz) ht

end Bernoulli.Reverse
