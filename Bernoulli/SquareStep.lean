module

public import Bernoulli.ProductUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A final border at a prime square

Separate cores invertible modulo the prime, cores of corank one,
and cores of larger corank. On the first class the unit condition
over the square follows from its reduction.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Sum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q m k : ℕ}

theorem augment_det_unit {K : Type} [CommRing K] {B : Matrix ι ι K} (hB : IsUnit B.det) (y : ι → K) (a : K) :
    (augment B y a).det = B.det * (a - y ⬝ᵥ B⁻¹ *ᵥ y) := by
  let := invertibleOfIsUnitDet B hB
  rw [augment,det_fromBlocks₂₂,invOf_eq_nonsing_inv,det_unique (n := Unit),Matrix.sub_apply,
    of_apply,dotProduct_mulVec]
  rfl

theorem map_shifted (f : ZMod p →+* ZMod q) (A : Sample ι) (T : Matrix ι ι (ZMod p)) :
    f.mapMatrix (binary (ZMod p) A + T) = binary (ZMod q) A + T.map f := by
  rw [map_add,RingHom.mapMatrix_apply,map_binary]
  rfl

theorem map_augment (f : ZMod p →+* ZMod q) (B : Matrix ι ι (ZMod p)) (x : ι → Bool)
    (t : ι → ZMod p) (a : ZMod p) :
    f.mapMatrix (augment B (wordVec (ZMod p) x + t) a) =
      augment (f.mapMatrix B) (wordVec (ZMod q) x + f ∘ t) (f a) := by
  have he (i : ι) : f ((wordVec (ZMod p) x + t) i) = (wordVec (ZMod q) x + f ∘ t) i := by
    simp only [Pi.add_apply,Function.comp_apply,wordVec_apply,map_add]
    cases x i <;> simp
  ext i j
  rcases i with ⟨⟨⟩⟩|i <;> rcases j with ⟨⟨⟩⟩|j <;> first | rfl | exact he _

variable [Fact q.Prime]

theorem square_final (h : PairRange q q m m k (Fintype.card ι))
    (T : Matrix ι ι (ZMod (q*q))) (hs : Tᵀ = T)
    (t : ι → ZMod (q*q)) (a : ZMod (q*q)) :
    prob (fun y : Sample ι × (ι → Bool) =>
      (augment (binary (ZMod (q*q)) y.1 + T) (wordVec (ZMod (q*q)) y.2 + t) a).det = 0) ≤
      1 / ((q*q:ℕ):ℝ) + 4*(1/2:ℝ)^k +
        ((rankTail (T.map (leftMod q q)) 1 / (q:ℝ) + 3*(1/2:ℝ)^k) +
          rankTail (T.map (leftMod q q)) 2) := by
  let f := leftMod q q
  let U := T.map f
  let D := fun A => binary (ZMod q) A + U
  let C := fun A => binary (ZMod (q*q)) A + T
  let E := fun A => (D A).det ≠ 0
  let F := fun A => (D A).det = 0
  have hU : Uᵀ = U := by
    change Tᵀ.map f = _
    rw [hs]
  have he (A) (ha : E A) : IsUnit (C A).det := by
    have hn : f (C A).det ≠ 0 := by rw [RingHom.map_det,map_shifted]; exact ha
    exact product_unit hn hn
  have h1 := (abs_le.mp (product_quad_uniform h T hs t a E he)).2
  have h2 := step_on_singular h.left U hU (f ∘ t) (f a) F (fun _ hh => hh)
  have h3 := prob_fst (Ω' := ι → Bool) (fun A => 2 ≤ defect (D A))
  have ht : prob F = rankTail U 1 := prob_congr fun _ => defect_pos.symm
  rw [ht] at h2
  have hq := (sub_le_iff_le_add'.mp h1).trans
    (add_le_add (div_le_div_of_nonneg_right (prob_le_one E) (by positivity)) le_rfl)
  refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add hq
    ((prob_or_le _ _).trans (add_le_add h2 h3.le))))
  apply prob_mono
  rintro ⟨A,x⟩ hx
  by_cases ha : E A
  · left
    refine ⟨ha,?_⟩
    have hh := he A ha
    rw [augment_det_unit hh] at hx
    have hz := hh.mul_left_cancel (hx.trans (mul_zero _).symm)
    exact (sub_eq_zero.mp hz).symm
  right
  by_cases hd : 2 ≤ defect (D A)
  · exact Or.inr hd
  have hx' := congrArg f hx
  rw [map_zero,RingHom.map_det,map_augment,map_shifted] at hx'
  have hp := defect_pos.mpr hx'
  have he' : defect (D A) ≤ 1 := by omega
  exact Or.inl ⟨not_ne_iff.mp ha,hp,he'.trans hp⟩

end Bernoulli
