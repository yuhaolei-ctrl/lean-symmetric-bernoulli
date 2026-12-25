module

public import Bernoulli.CyclicIndex
import Mathlib.Tactic.Ring

/-!
# Clearing denominators on an integer span
-/

@[expose] public section

namespace Bernoulli

open Matrix Module Submodule

variable {I J : Type} [Fintype I] [DecidableEq I]
  {B : Sample I} {v x y : I → ℤ} {d : ℕ} {L : Parity.Grid I}

def Cleared (B : Sample I) (d : ℕ) (L : Parity.Grid I) :=
  ∀ x ∈ L, ∀ y ∈ L, Whole ((d:ℝ) * dualPair B x y)

omit [Fintype I] [DecidableEq I] in
theorem whole_extend {f : (I → ℤ) → ℝ} {S : Set (I → ℤ)} (h0 : f 0 = 0)
    (ha : ∀ u v, f (u+v) = f u + f v) (hm : ∀ (k : ℤ) u, f (k • u) = (k:ℝ) * f u)
    (hf : ∀ z ∈ S, Whole (f z)) (hx : x ∈ span ℤ S) : Whole (f x) := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact hf v hv
  | zero => rw [h0]; exact Whole.zero
  | add v w _ _ hv hw => rw [ha]; exact hv.add hw
  | smul a v _ hv => rw [hm]; exact hv.scale _

theorem clear_span_one {S : Set (I → ℤ)}
    (h : ∀ z ∈ S, Whole ((d:ℝ) * dualPair B z y)) (hx : x ∈ span ℤ S) :
    Whole ((d:ℝ) * dualPair B x y) := by
  apply whole_extend (f := fun z => (d:ℝ) * dualPair B z y) _ _ _ h hx
  · rw [dualPair,Parity.realVec_zero,zero_dotProduct,mul_zero]
  · intro u v
    rw [dual_add,mul_add]
  · intro k u
    rw [dual_smul,mul_left_comm]

theorem clear_span (hB : ¬BitSingular B) (v : I → ℤ) {S : Set (I → ℤ)}
    (hS : ∀ z ∈ S, Whole (dualPair B z z)) :
    Cleared B (cyclicIndex B v ^ 2) (span ℤ S) := by
  intro x hx y hy
  apply clear_span_one _ hx
  intro z hz
  rw [dual_symm]
  exact clear_span_one (fun w hw => cyclic_clear hB v (hS w hw) (hS z hz)) hy

theorem clear_lattice (hB : ¬BitSingular B) (v : I → ℤ) {X : J → I → ℤ}
    (hX : ∀ i, Whole (dualPair B (X i) (X i))) (S : Set J) :
    Cleared B (cyclicIndex B v ^ 2) (Parity.lattice X S) := by
  have ht := clear_span hB v (S := Set.range X) (by rintro _ ⟨i,rfl⟩; exact hX i)
  have he : Parity.lattice X S ≤ span ℤ (Set.range X) := by
    apply span_le.mpr
    rintro _ ⟨i,_,j,_,rfl⟩
    exact Submodule.sub_mem _ (subset_span ⟨i,rfl⟩) (subset_span ⟨j,rfl⟩)
  exact fun x hx y hy => ht x (he hx) y (he hy)

/-- The intersection of a cyclic subgroup of the cokernel with the
image of an arbitrary sublattice is still cyclic. -/
theorem subcyclic (B : Sample I) (v : I → ℤ) (L : Parity.Grid I) :
    ∃ z ∈ L, ∀ x ∈ L, x ∈ plusOne B v → ∃ k : ℤ, x - k • z ∈ imageGrid B := by
  let M := imageGrid B
  let K : Ideal ℤ := (M ⊔ L : Parity.Grid I).comap (LinearMap.toSpanSingleton ℤ _ v)
  let t := Submodule.IsPrincipal.generator K
  have hh : t • v ∈ (M ⊔ L : Parity.Grid I) := Submodule.IsPrincipal.generator_mem K
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hh
  refine ⟨z,hz,?_⟩
  intro x hx hv
  obtain ⟨j,hj⟩ := one_coefficient hv
  have hk : j ∈ K := by
    change j • v ∈ M ⊔ L
    exact Submodule.mem_sup.mpr ⟨_,M.neg_mem hj,x,hx,by abel⟩
  obtain ⟨k,hk'⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator K).mp hk
  have hm : j • v = k • (y+z) := by
    rw [he,smul_smul]
    exact congrArg (fun a : ℤ => a • v) hk'
  refine ⟨k,?_⟩
  have h1 := M.add_mem hj (M.smul_mem k hy)
  rwa [hm,smul_add,← sub_sub,sub_right_comm,sub_add_cancel] at h1

end Bernoulli
