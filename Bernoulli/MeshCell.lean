module

public import Bernoulli.MeshPreimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A large fiber of the box modulo an integer matrix
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {D : Type} [Fintype D] [DecidableEq D] {R q : ℕ} {M : Matrix D D ℤ}

theorem mesh_cell (hM : M.det ≠ 0) (hp : 0 < R) :
    ∃ (T : Type), Finite T ∧ Nonempty T ∧ ∃ v : T → D → ℤ,
      Function.Injective v ∧ (∀ t u i, |(M *ᵥ (v t - v u)) i| ≤ (R:ℤ)) ∧
      Fintype.card D * Real.log (R:ℝ) ≤ totalLog T + Real.log (M.det.natAbs:ℝ) := by
  classical
  let L := LinearMap.range M.toLin'
  let Y := (D → ℤ) ⧸ L
  have hd : Nat.card Y = M.det.natAbs := (det_index hM).symm
  have : Finite Y := Nat.finite_of_card_ne_zero (hd.trans_ne (Int.natAbs_pos.mpr hM).ne')
  have : Nonempty (Fin R) := ⟨⟨0,hp⟩⟩
  let u := fun (x : D → Fin R) (i : D) => ((x i).val:ℤ)
  let f : (D → Fin R) → Y := fun x => L.mkQ (u x)
  obtain ⟨S,⟨a,ha⟩,he,hl⟩ := log_fiber f
  have h (s : S) : ∃ z, M *ᵥ z = u s - u a :=
    (Submodule.Quotient.eq L).mp (he _ s.property a ha)
  choose v hv using h
  refine ⟨S,inferInstance,⟨⟨a,ha⟩⟩,v,?_,?_,?_⟩
  · intro t s ht
    have hu : u t = u s := sub_left_inj.mp ((hv t).symm.trans
      ((congrArg M.mulVec ht).trans (hv s)))
    exact Subtype.ext (funext fun i => Fin.ext (Int.natCast_inj.mp (congrFun hu i)))
  · intro t s i
    rw [mulVec_sub,hv,hv,sub_sub_sub_cancel_right,Pi.sub_apply,abs_le]
    unfold u
    have := (t.val i).isLt
    have := (s.val i).isLt
    omega
  · have he' := sizeLog_mono (Set.range_nonempty f) (Set.subset_univ _)
    rw [show sizeLog (Set.univ : Set Y) = Real.log (M.det.natAbs:ℝ) by
      rw [sizeLog,Set.ncard_univ,hd]] at he'
    rw [totalLog,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := D),
      Nat.cast_pow,Real.log_pow] at hl
    exact hl.trans (add_le_add le_rfl he')

theorem real_cell {A : Matrix D D ℝ} (hA : A.det ≠ 0) (hr : 0 < R) :
    ∃ (T : Type), Finite T ∧ Nonempty T ∧ ∃ v : T → D → ℤ,
      Function.Injective v ∧ (∀ t u i, |(A *ᵥ realVec (v t - v u)) i| ≤ 2*(R:ℝ)) ∧
      Fintype.card D * Real.log (R:ℝ) ≤ totalLog T + Real.log (2 * |A.det|) := by
  have ha : 0 < |A.det| := abs_pos.mpr hA
  obtain ⟨q,M,hq,hm,hb,hc⟩ := grid_mesh hA
    (show 0 < ((Fintype.card D:ℝ)+1)⁻¹ by positivity)
  obtain ⟨hd,he⟩ := mesh_det hq hm
  obtain ⟨T,hT,hT',v,hi,hv,hl⟩ := mesh_cell hd (Nat.mul_pos hq hr)
  refine ⟨T,hT,hT',v,hi,fun u w i => mesh_preimage hq hm hc (hv u w) i,?_⟩
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hl
  have h1 := Real.log_le_log (abs_pos.mpr hm) hb
  have h2 : 0 < M.det.natAbs := Int.natAbs_pos.mpr hd
  rw [he,Real.log_div (by positivity) (by positivity),Real.log_pow] at h1
  linarith only [hl,h1]

end Bernoulli.Parity
