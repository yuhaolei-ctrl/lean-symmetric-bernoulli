module

public import Bernoulli.ProjectionSlice
import Mathlib.Tactic.Linarith

/-!
# A flip recurrence for small projections of independent bits
-/

@[expose] public section

namespace Bernoulli.Bulk

open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I] {V : Space I} {a b : ℝ}

def toggle (i : I) := xorWord (fun j => decide (j = i))

theorem toggle_dot (x : I → Bool) (i : I) (v : I → ℝ) :
    colVec (toggle i x) ⬝ᵥ v =
      colVec x ⬝ᵥ v + (if x i then -v i else v i) := by
  unfold dotProduct
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => colVec x j * v j)
    (mem_univ i)]
  have hs : ∑ j ∈ univ.erase i, colVec (toggle i x) j * v j =
      ∑ j ∈ univ.erase i, colVec x j * v j := by
    refine sum_congr rfl fun j hj => ?_
    have h : toggle i x j = x j := by
      change (x j ^^ decide (j = i)) = x j
      simp [(mem_erase.mp hj).1]
    simp only [colVec,h]
  rw [hs]
  have ht : toggle i x i = !(x i) := by
    change (x i ^^ decide (i = i)) = !(x i)
    simp
  cases h : x i <;> simp [colVec,ht,h,bit] <;> ring

theorem small_slice_toggle {v : I → ℝ} {i : I} {x : I → Bool}
    (h : Small (slice V v i) b (toggle i x)) : Small (slice V v i) b x := by
  intro w hw
  have hh : w i = 0 := hw.2
  have he := h w hw
  simpa only [toggle_dot,hh,neg_zero,ite_self,add_zero] using he

theorem projection_step {v : I → ℝ} {i : I}
    (hv : v ∈ V) (he : energy v = v i) (ha : 4*a ≤ v i) (b : ℝ) :
    prob (Small V b) + prob (Small V b) ≤
      prob (Small (slice V v i) b) + prob (Small (slice V v i) (b-a)) := by
  let P := fun x => Small V b (toggle i x)
  have hh : prob P = prob (Small V b) := prob_equiv (toggle i) fun _ => Iff.rfl
  refine (congrArg (fun z => prob (Small V b) + z) hh.symm).le.trans ?_
  rw [← prob_or_add_and]
  apply add_le_add
  · apply prob_mono
    rintro x (hx|hx)
    · exact hx.restrict_slice v i
    · exact small_slice_toggle (Small.restrict_slice hx v i)
  apply prob_mono
  rintro x ⟨h1,h2⟩
  have ht : v i ≤ 2 * |colVec x ⬝ᵥ v| ∨ v i ≤ 2 * |colVec (toggle i x) ⬝ᵥ v| := by
    by_contra! hf
    have hu := abs_lt.mp (show |colVec x ⬝ᵥ v| < v i / 2 by linarith only [hf.1])
    have hl := abs_lt.mp (show |colVec (toggle i x) ⬝ᵥ v| < v i / 2 by linarith only [hf.2])
    rw [toggle_dot] at hl
    split at hl <;> linarith only [hu,hl]
  rcases ht with ht|ht
  · exact h1.reduce hv he ha ht
  exact small_slice_toggle (Small.reduce h2 hv he ha ht)

end Bernoulli.Bulk
