module

public import Bernoulli.BulkTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion outside a low dimensional exceptional space

Choose a contracted subspace of maximal dimension. Testing new
directions against the associated bilinear form suffices to ensure
expansion. There is no spectral decomposition in the argument.
-/

@[expose] public section

namespace Bernoulli.Bulk

open Matrix Module Submodule

variable {I : Type} [Fintype I] {V : Space I} {T : ℝ} {r : ℕ}
  {A : Sample I} {x : I → ℝ}

theorem energy_expand (v w : I → ℝ) (c : ℝ) :
    energy (v + c • w) = energy v + 2*c*(v ⬝ᵥ w) + c^2 * energy w := by
  rw [← dot_self,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,
    smul_dotProduct,dotProduct_comm w v,dot_self,dot_self,energy_smul,smul_eq_mul]
  ring

theorem maximal (A : Sample I) (T : ℝ) :
    ∃ V, Contracts T A V ∧ ∀ W, V ≤ W → Contracts T A W → V = W := by
  classical
  let p := fun r => ∃ V : Space I, finrank ℝ V = r ∧ Contracts T A V
  have h : p 0 := by
    refine ⟨⊥,finrank_bot _ _,?_⟩
    intro v hv
    simp [show v = 0 from hv,energy]
  obtain ⟨V,hv,hc⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card I)) h
  refine ⟨V,hc,?_⟩
  intro W hw hh
  apply eq_of_le_of_finrank_eq hw
  refine le_antisymm (finrank_mono hw) ?_
  rw [hv]
  by_contra! he
  exact Nat.findGreatest_is_greatest he (W.finrank_le.trans (finrank_pi _).le) ⟨W,rfl,hh⟩

def deviation (A : Sample I) (T : ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  ((bits A)ᵀ * bits A).mulVecLin - T • LinearMap.id

theorem deviation_dot (A : Sample I) (T : ℝ) (v w : I → ℝ) :
    deviation A T v ⬝ᵥ w = (bits A *ᵥ v) ⬝ᵥ (bits A *ᵥ w) - T * (v ⬝ᵥ w) := by
  change (((bits A)ᵀ * bits A) *ᵥ v - T • v) ⬝ᵥ w = _
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,← mulVec_mulVec,
    mulVec_transpose,dotProduct_mulVec]

theorem Contracts.extend (h : Contracts T A V) (hx : energy (bits A *ᵥ x) ≤ T * energy x)
    (ho : ∀ w ∈ V.map (deviation A T), w ⬝ᵥ x = 0) :
    Contracts T A (V ⊔ span ℝ {x}) := by
  intro y hy
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have he := ho _ ⟨v,hv,rfl⟩
  rw [deviation_dot] at he
  rw [mulVec_add,mulVec_smul,energy_expand,energy_expand]
  linarith only [h v hv,mul_le_mul_of_nonneg_left hx (sq_nonneg c),
    congrArg (fun t => c*t) he]

theorem expansion (h : ¬ManySmall T r A) :
    ∃ U : Space I, finrank ℝ U < r ∧ ∀ x, (∀ w ∈ U, w ⬝ᵥ x = 0) →
      T * energy x ≤ energy (bits A *ᵥ x) := by
  obtain ⟨V,hv,hm⟩ := maximal A T
  refine ⟨V.map (deviation A T),lt_of_le_of_lt (Submodule.finrank_map_le _ _)
    (lt_of_not_ge fun hr => h ⟨V,hr,hv⟩),?_⟩
  intro x ho
  by_contra! he
  have hh := hm _ le_sup_left (hv.extend he.le ho)
  have hx : x ∈ V := by
    rw [hh]
    exact (show span ℝ {x} ≤ V ⊔ span ℝ {x} from le_sup_right) (subset_span rfl)
  have hc := ho _ ⟨x,hx,rfl⟩
  rw [deviation_dot,dot_self,dot_self] at hc
  exact he.ne (sub_eq_zero.mp hc)

end Bernoulli.Bulk
