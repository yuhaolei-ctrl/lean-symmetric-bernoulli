module

public import Bernoulli.ScalarPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the changes in self-pairing at each extension
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}
variable {w : Unit ⊕ I → ℤ} {a : ℤ} {x y : I → ℤ}

variable {U : J → Unit ⊕ I → ℤ} {V : J → I → ℤ} {s : J → Fin n → Bool}
variable {B : Sample (Fin n)} {C : Mat (Unit ⊕ Fin n)} {E : Mat (Unit ⊕ Unit ⊕ Fin n)}

noncomputable def gram (A : Mat I) (V : J → I → ℤ) :=
  Matrix.of fun i j => pair A (V i) (V j)

def Binned (m : ℕ) (P Q : Matrix J J ℝ) :=
  ∃ e : J → bins m, ∀ i j k, e i = e j → e i = e k →
    |mixed P i j k k - mixed Q i j k k| ≤ 1/2

theorem gram_step (hs : Aᵀ = A) (ha : A.det ≠ 0) (hd : (augment A v d).det ≠ 0)
    (hh : ∀ i, |pair (augment A v d) (U i) (U i) - pair A (rest (U i)) (rest (U i))| ≤
      (m:ℝ)^2) :
    Binned m (gram (augment A v d) U) (gram A (fun i => rest (U i))) := by
  let P := gram (augment A v d) U - gram A (fun i => rest (U i))
  have he (i j) : P i j = diff A v (U i)*diff A v (U j) / pivot A v d := by
    simp only [P,gram,Matrix.sub_apply,of_apply,schur hs ha hd,add_sub_cancel_left]
  obtain ⟨e,ht⟩ := bin_rank_one (f := fun i => diff A v (U i)) he hh
  refine ⟨e,fun i j k hij hik => ?_⟩
  convert ht i j k hij hik using 2
  simp only [mixed,P,Matrix.sub_apply]
  ring

theorem uncorrected (hs : Aᵀ = A) (ha : A.det ≠ 0) (L : Labels A g)
    (hh : ∀ i, Whole (pair A (V i) (V i))) :
    ∃ e : J → Code A g, Rectangles e (gram A V) := by
  have he : gram A V = corrected A V 0 0 := by
    ext i j
    simp [gram,corrected,axis]
  have hu (i) : Whole (corrected A V 0 0 i i) := by rw [← he]; exact hh i
  rw [he]
  exact integral_rectangles hs ha L hu

theorem corrected_gram (hs : Aᵀ = A) (ha : A.det ≠ 0) (hc : (augment A v d).det ≠ 0)
    (L : Labels A g) (hh : ∀ i, Whole (pair (augment A v d) (U i) (U i))) :
    ∃ e : J → Code A g, Rectangles e (gram (augment A v d) U) := by
  obtain ⟨e,he⟩ := compatible hs ha hc L U hh
  refine ⟨e,fun i j k l hij hik hil => ?_⟩
  rw [gram,pair_mixed]
  exact he i j k l hij hik hil

theorem trivial_bin (m : ℕ) (P : Matrix J J ℝ) : Binned m P P := by
  refine ⟨fun _ => ⟨0,zero_box _⟩,fun _ _ _ _ _ => ?_⟩
  norm_num

end Bernoulli.Reverse
