module

public import Bernoulli.LatticeStep

/-!
# Choosing generators of full rank modulo every prime

Among integral enlargements of a given lattice, minimize the absolute
determinant on a fixed set of independent rows. Any modular dependence
would give a further enlargement and a strictly smaller determinant.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Module

variable {ι κ K : Type} [Fintype κ] [DecidableEq κ] [Field K]

theorem minor_product {R : Type} [CommRing R] (W : Matrix ι κ R) (C : Matrix κ κ R)
    (i : κ → ι) : ((W*C).submatrix i id).det = (W.submatrix i id).det * C.det := by
  rw [submatrix_mul W C i id id Function.bijective_id,submatrix_id_id,det_mul]

theorem primitive_factor (W : Matrix ι κ ℤ) (i : κ → ι) (hi : (W.submatrix i id).det ≠ 0) :
    ∃ (P : Matrix ι κ ℤ) (L : Matrix κ κ ℤ), W = P*L ∧ L.det ≠ 0 ∧
      ∀ (q : ℕ) [Fact q.Prime], Function.Injective (P.map (Int.castRingHom (ZMod q))).mulVec := by
  classical
  let R := fun d : ℕ => ∃ (P : Matrix ι κ ℤ) (L : Matrix κ κ ℤ),
    W = P*L ∧ (P.submatrix i id).det.natAbs = d
  have hex : ∃ d, R d := ⟨_,W,1,(Matrix.mul_one W).symm,rfl⟩
  obtain ⟨P,L,hW,hP⟩ := Nat.find_spec hex
  rw [hW,minor_product] at hi
  have hp := (mul_ne_zero_iff.mp hi).1
  refine ⟨P,L,hW,(mul_ne_zero_iff.mp hi).2,?_⟩
  intro q hq
  by_contra hn
  obtain ⟨P',C,he,hc⟩ := enlarge_of_drop P hn
  have hmin : Nat.find hex ≤ (P'.submatrix i id).det.natAbs :=
    Nat.find_min' hex ⟨P',C*L,by rw [hW,he,Matrix.mul_assoc],rfl⟩
  have hpos := Int.natAbs_pos.mpr hp
  rw [he,minor_product,hc,Int.natAbs_mul,Int.natAbs_natCast] at hP hpos
  have hp' := (Nat.mul_pos_iff_of_pos_right hq.out.pos).mp hpos
  have hlt := Nat.mul_lt_mul_of_pos_left hq.out.one_lt hp'
  rw [mul_one] at hlt
  omega

variable [Fintype ι]

theorem full_minor {A : Matrix ι κ K} (ha : Function.Injective A.mulVec) :
    ∃ i : κ ↪ ι, (A.submatrix i id).det ≠ 0 := by
  classical
  obtain ⟨τ,a,hinj,hspan,hli⟩ := exists_linearIndependent' K A.row
  let := hli.finite
  let := Fintype.ofFinite τ
  have hr : A.rank = Fintype.card κ :=
    (LinearMap.finrank_range_of_inj (f := A.mulVecLin) ha).trans (finrank_pi _)
  have he : Fintype.card κ = Fintype.card τ := by
    rw [← hr,rank_eq_finrank_span_row,← hspan]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  let e : κ ≃ τ := Fintype.equivOfCardEq he
  let i : κ ↪ ι := ⟨a ∘ e,hinj.comp e.injective⟩
  refine ⟨i,?_⟩
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← vecMul_injective_iff_isUnit,
    vecMul_injective_iff]
  exact hli.comp e e.injective

theorem primitive_of_real (W : Matrix ι κ ℤ)
    (hW : Function.Injective (W.map (Int.castRingHom ℝ)).mulVec) :
    ∃ (P : Matrix ι κ ℤ) (L : Matrix κ κ ℤ), W = P*L ∧ L.det ≠ 0 ∧
      ∀ (q : ℕ) [Fact q.Prime], ∃ i : κ ↪ ι,
        ((P.map (Int.castRingHom (ZMod q))).submatrix i id).det ≠ 0 := by
  obtain ⟨i,hi⟩ := full_minor hW
  have hn : (W.submatrix i id).det ≠ 0 := by
    intro he
    apply hi
    change ((Int.castRingHom ℝ).mapMatrix (W.submatrix i id)).det = 0
    rw [← RingHom.map_det,he,map_zero]
  obtain ⟨P,L,he,hl,hp⟩ := primitive_factor W i hn
  exact ⟨P,L,he,hl,fun q _ => full_minor (hp q)⟩

end Bernoulli
