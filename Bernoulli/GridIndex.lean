module

public import Bernoulli.RoundGrid
import Mathlib.Tactic.Linarith

/-!
# An index bound from an integral packing

Translate the packing by one short representative of each coset.
The translated sets are pairwise disjoint.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {D T : Type} [Fintype D] {K R : ℕ} {L : Grid D}

theorem packed_index [Finite T] (h : smallSpan L K = ⊤)
    (v : T → D → ℤ) (hi : Function.Injective v)
    (hm : ∀ t, v t ∈ L) (hb : ∀ t i, |v t i| ≤ (R:ℤ)) :
    Nat.card ((D → ℤ) ⧸ L) * Nat.card T ≤
      (2*(Fintype.card D * K + R)+1)^Fintype.card D := by
  obtain ⟨w,hw⟩ := coset_bound h
  let Y := (D → ℤ) ⧸ L
  let f : Y × T → D → ℤ := fun p => w p.1 + v p.2
  have hf : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,z⟩ he
    change w a + v u = w b + v z at he
    have hs := hw.separate a b (by
      rw [sub_eq_sub_iff_add_eq_add.mpr (show w a + v u = v z + w b by
        rw [he,add_comm (w b)])]
      exact L.sub_mem (hm z) (hm u))
    subst a
    exact Prod.ext rfl (hi (add_left_cancel he))
  have hh (p : Y × T) (i : D) : |f p i| ≤ ((Fintype.card D*K+R:ℕ):ℤ) := by
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hw.small _ _) (hb _ _))
  simpa only [Nat.card_prod,Y] using box_count hh hf

variable [DecidableEq D] {M : Matrix D D ℤ}

theorem int_injective (hd : M.det ≠ 0) : Function.Injective M.mulVec := by
  intro a b he
  by_contra h
  exact hd (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨a-b,sub_ne_zero.mpr h,by rw [mulVec_sub,he,sub_self]⟩)

theorem det_index (hd : M.det ≠ 0) :
    M.det.natAbs = Nat.card ((D → ℤ) ⧸ LinearMap.range M.toLin') := by
  let e := LinearEquiv.ofInjective M.toLin' (int_injective hd)
  have ht := Submodule.natAbs_det_equiv (LinearMap.range M.toLin') e
  change (LinearMap.det M.toLin').natAbs = _ at ht
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin'] at ht
  exact ht

theorem real_onto (hd : M.det ≠ 0) :
    Function.Surjective (M.map (Int.castRingHom ℝ)).mulVec := by
  rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det]
  change IsUnit ((Int.castRingHom ℝ).mapMatrix M).det
  rw [← RingHom.map_det,isUnit_iff_ne_zero,Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hd

theorem minor_small_span (hd : M.det ≠ 0)
    (hc : ∀ j, realVec (M.col j) ∈ smallSpan (LinearMap.range M.toLin') K) :
    smallSpan (LinearMap.range M.toLin') K = ⊤ := by
  let A := M.map (Int.castRingHom ℝ)
  have h : LinearMap.range A.toLin' = ⊤ := LinearMap.range_eq_top.mpr (real_onto hd)
  apply eq_top_iff.mpr
  rw [← h,Matrix.range_toLin']
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact hc j

end Bernoulli.Parity
