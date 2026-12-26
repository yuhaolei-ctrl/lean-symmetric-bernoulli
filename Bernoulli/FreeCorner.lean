module

public import Bernoulli.PrimeWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinates onto which a symmetric nullspace projects
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Module

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] {r : ℕ}

def Free (K : Type) [Field K] (e : J ↪ I) (A : Sample I) :=
  ∀ u : J → K, ∃ x : I → K, binary K A *ᵥ x = 0 ∧ x ∘ e = u

omit [Fintype J] in
theorem free_minor {e : J ↪ I} {A : Sample I} (h : Free K e A)
    {D : Type} (a : D ↪ J) : Free K (a.trans e) A := by
  intro u
  obtain ⟨v,hv,he⟩ := h (Function.extend a u 0)
  refine ⟨v,hv,funext fun i => ?_⟩
  exact (congrFun he (a i)).trans (a.injective.extend_apply _ _ _)

theorem free_coords (A : Sample I) (h : r ≤ defect (binary K A)) :
    ∃ e : Fin r ↪ I, Free K e A := by
  let M := binary K A
  let V := M.mulVecLin.range
  have hd : codim V = defect M := by
    have he := codim_add_dim V
    change codim V + M.rank = _ at he
    exact Nat.add_right_cancel (he.trans ((rank_defect M).symm.trans (Nat.add_comm _ _)))
  obtain ⟨Q⟩ := chart_exists V
  have hf : Free K Q.pos A := by
    intro u
    refine ⟨Q.dual u,?_,Q.dual_pos _⟩
    funext i
    classical
    let w : I → K := Pi.single i 1
    have he : M *ᵥ w ∈ V := ⟨w,rfl⟩
    have h0 := Q.dual_dot u (M *ᵥ w)
    rw [(Q.mem_iff _).mp he,dotProduct_zero] at h0
    change (M *ᵥ Q.dual u) i = _
    have ht : Mᵀ = M := by ext a b; exact binary_symm A b a
    have h1 : Q.dual u ⬝ᵥ (M *ᵥ w) = 0 := h0.symm
    rw [dotProduct_mulVec,← mulVec_transpose,ht,show w = Pi.single i (1:K) from rfl,
      dotProduct_single,mul_one] at h1
    exact h1
  have hr : r ≤ codim V := h.trans_eq hd.symm
  exact ⟨_,free_minor hf (Fin.castLEEmb hr)⟩

/-- A bilinear form supported on a corner can be tested with arbitrary lifts. -/
theorem corner_form (e : J ↪ I) (M : Matrix I I K)
    (h : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → M i j = 0) (v w : I → K) :
    v ⬝ᵥ (M *ᵥ w) = (v ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (w ∘ e)) := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    simp [mulVec,dotProduct,h i _ (Or.inl hi)]
  intro i
  apply congrArg (fun x => v (e i) * x)
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by simp [h _ j (Or.inr hj)]) (fun _ => rfl)

theorem corner_unique (e : J ↪ I) {A B : Sample I} (ha : Free K e A) (hb : Free K e B)
    (h : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → A s(i,j) = B s(i,j)) :
    sub A e = sub B e := by
  classical
  let M := binary K A - binary K B
  have hm (i j) (hij : i ∉ Set.range e ∨ j ∉ Set.range e) : M i j = 0 := by
    simp [M,h i j hij]
  funext p
  induction p using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨v,hv,he⟩ := ha (Pi.single i 1)
    obtain ⟨w,hw,hf⟩ := hb (Pi.single j 1)
    have ht : (binary K A)ᵀ = binary K A := by ext a b; exact binary_symm A b a
    have hz : v ⬝ᵥ (M *ᵥ w) = 0 := by
      unfold M
      rw [sub_mulVec,hw,sub_zero,dotProduct_mulVec,← mulVec_transpose,
        ht,hv,zero_dotProduct]
    rw [corner_form e M hm,he,hf,single_dotProduct,one_mul,mulVec_single_one,
      Matrix.col_apply,submatrix_apply] at hz
    exact pick_injective (one_ne_zero : (1:K) ≠ 0) (sub_eq_zero.mp hz)

end Bernoulli.Profile
