module

public import Bernoulli.GridIndex

/-!
# Matrices of integral bases and their projections
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I D J : Type} {L : Grid I} (e : Basis D ℤ L)

noncomputable def frame : Matrix I D ℤ := Matrix.of fun i j => (e j).val i

variable [Fintype D]

theorem frame_mul (c : D → ℤ) :
    frame e *ᵥ c = (e.equivFun.symm c).val := by
  have he := e.sum_equivFun (e.equivFun.symm c)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [← he]
  funext i
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,frame,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem frame_apply (v : L) : frame e *ᵥ e.equivFun v = v.val := by
  rw [frame_mul,LinearEquiv.symm_apply_apply]

theorem frame_injective : Function.Injective (frame e).mulVec := by
  intro c d he
  rw [frame_mul,frame_mul] at he
  exact e.equivFun.symm.injective (Subtype.ext he)

theorem frame_minor (u : D → I) (v : L) :
    (frame e).submatrix u id *ᵥ e.equivFun v = v.val ∘ u := by
  funext i
  exact congrFun (frame_apply e v) (u i)

variable [DecidableEq D]

theorem minor_injective {u : D → I} (hd : ((frame e).submatrix u id).det ≠ 0) :
    Function.Injective (fun v : L => v.val ∘ u) := by
  intro v w he
  change v.val ∘ u = w.val ∘ u at he
  rw [← frame_minor e u v,← frame_minor e u w] at he
  exact e.equivFun.injective (int_injective hd he)

theorem minor_mem (u : D → I) (v : I → ℤ) (hv : v ∈ L) :
    v ∘ u ∈ LinearMap.range ((frame e).submatrix u id).toLin' :=
  ⟨e.equivFun ⟨v,hv⟩,frame_minor e u ⟨v,hv⟩⟩

variable {S : Set J} {x : J → I → ℤ} {K : ℕ}

theorem lattice_real (hx : ∀ j i, |x j i| ≤ (K:ℤ))
    (e : Basis D ℤ (lattice x S)) (u : D → I) {v : I → ℤ} (hv : v ∈ lattice x S) :
    realVec (v ∘ u) ∈ smallSpan (LinearMap.range ((frame e).submatrix u id).toLin') (2*K) := by
  let W := smallSpan (LinearMap.range ((frame e).submatrix u id).toLin') (2*K)
  change realVec (v ∘ u) ∈ W
  unfold lattice at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    refine subset_span ⟨v ∘ u,minor_mem e u _ (subset_span hv),?_,rfl⟩
    obtain ⟨j,hj,k,hk,rfl⟩ := hv
    intro i
    rw [Function.comp_apply,Pi.sub_apply,abs_le]
    have := abs_le.mp (hx j (u i))
    have := abs_le.mp (hx k (u i))
    omega
  | zero =>
    have he : realVec ((0 : I → ℤ) ∘ u) = 0 := by ext; simp [realVec]
    rw [he]
    exact W.zero_mem
  | add v w _ _ hv hw =>
    have he : realVec ((v+w) ∘ u) = realVec (v ∘ u) + realVec (w ∘ u) := by
      ext; simp [realVec]
    rw [he]
    exact W.add_mem hv hw
  | smul a v _ hv =>
    change realVec (a • (v ∘ u)) ∈ W
    rw [realVec_smul]
    exact W.smul_mem _ hv

theorem lattice_minor_bound {T : Type} [Finite T] {R : ℕ} (hx : ∀ j i, |x j i| ≤ (K:ℤ))
    (e : Basis D ℤ (lattice x S)) (u : D → I)
    (v : T → lattice x S) (hi : Function.Injective v)
    (hb : ∀ t i, |(v t).val i| ≤ (R:ℤ)) :
    ((frame e).submatrix u id).det.natAbs * Nat.card T ≤
      (2*(Fintype.card D * (2*K) + R)+1)^Fintype.card D := by
  by_cases hd : ((frame e).submatrix u id).det = 0
  · simp [hd]
  rw [det_index hd]
  have hs := minor_small_span hd (K := 2*K) (fun j => lattice_real hx e u (e j).property)
  exact packed_index hs (fun t => (v t).val ∘ u) ((minor_injective e hd).comp hi)
    (fun t => minor_mem e u _ (v t).property) (fun t i => hb t (u i))

end Bernoulli.Parity
