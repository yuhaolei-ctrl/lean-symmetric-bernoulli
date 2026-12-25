module

public import Bernoulli.Projector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutting down the dimension and the squared projection budget
-/

@[expose] public section

namespace Bernoulli.Bulk

open Module Matrix Finset

variable {I : Type} [Fintype I] {V : Space I} {a b : ℝ}

def orth (v : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun w := v ⬝ᵥ w
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem cut_rank (V : Space I) (f : (I → ℝ) →ₗ[ℝ] ℝ) :
    finrank ℝ V ≤ finrank ℝ (V ⊓ LinearMap.ker f : Space I) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker f)
  have h2 := (V ⊔ LinearMap.ker f : Space I).finrank_le
  have h3 := f.finrank_range_add_finrank_ker
  have h4 := (LinearMap.range f).finrank_le
  rw [finrank_self] at h4
  omega

def slice (V : Space I) (v : I → ℝ) (i : I) : Space I :=
  (V ⊓ LinearMap.ker (orth v)) ⊓ LinearMap.ker (LinearMap.proj i)

theorem slice_rank (V : Space I) (v : I → ℝ) (i : I) :
    finrank ℝ V ≤ finrank ℝ (slice V v i) + 2 := by
  have h1 := cut_rank V (orth v)
  have h2 := cut_rank (V ⊓ LinearMap.ker (orth v)) (LinearMap.proj i)
  unfold slice
  omega

/-- Dual description of a bound on the squared length of a projection. -/
def Small (V : Space I) (b : ℝ) (x : I → Bool) : Prop :=
  ∀ v ∈ V, 2 * (colVec x ⬝ᵥ v) ≤ b + energy v

variable {v w : I → ℝ} {i : I} {x y : I → Bool}

theorem Small.nonneg (h : Small V b x) : 0 ≤ b := by
  simpa [energy] using h 0 (Submodule.zero_mem _)

theorem Small.restrict_slice (h : Small V b x) (v : I → ℝ) (i : I) :
    Small (slice V v i) b x := fun z hz => h z hz.1.1

theorem energy_orthogonal (h : v ⬝ᵥ w = 0) (t : ℝ) :
    energy (w + t • v) = energy w + t^2 * energy v := by
  rw [← dot_self,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
    smul_dotProduct,dotProduct_comm w v,h,smul_zero,zero_add,add_zero,
    dot_self,dot_self,energy_smul]

theorem Small.reduce (h : Small V b x) (hv : v ∈ V) (he : energy v = v i)
    (ha : 4*a ≤ v i) (hx : v i ≤ 2 * |colVec x ⬝ᵥ v|) : Small (slice V v i) (b-a) x := by
  intro w hw
  have ho : v ⬝ᵥ w = 0 := hw.1.2
  have hh (c : ℝ) := h _ (V.add_mem hw.1.1 (V.smul_mem c hv))
  simp only [energy_orthogonal ho,dotProduct_add,dotProduct_smul,smul_eq_mul,he] at hh
  rcases le_total 0 (colVec x ⬝ᵥ v) with hp|hp
  · rw [abs_of_nonneg hp] at hx
    linarith only [hx,ha,hh (1/2)]
  rw [abs_of_nonpos hp] at hx
  linarith only [hx,ha,hh (-1/2)]

end Bernoulli.Bulk
