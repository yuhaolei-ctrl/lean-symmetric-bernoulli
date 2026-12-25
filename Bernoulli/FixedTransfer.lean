module

public import Bernoulli.FixedMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of one real inverse-form level to the prime field

No size bound is needed on the target or on the integral vector. Divide
the input by its content. On matrices invertible modulo q, equality at
a real target gives an integer cross-product identity. Thus one common
target in the prime field suffices, even for an arbitrary real target.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι : Type} {q : ℕ} [Fact q.Prime]

theorem primitive_vector {y : ι → ℤ} (hy : y ≠ 0) :
    ∃ (v : ι → ℤ) (a : ℤ), y = a • v ∧ a ≠ 0 ∧
      ∀ (q : ℕ) [Fact q.Prime], (fun i => (v i : ZMod q)) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  let W := Matrix.of fun i (_ : Unit) => y i
  have hw : (W.submatrix (fun _ : Unit => i) id).det ≠ 0 := by
    rw [det_unique]; exact hi
  obtain ⟨P,L,he,hl,hp⟩ := primitive_factor W _ hw
  rw [det_unique] at hl
  refine ⟨fun j => P j (),L () (),?_,hl,?_⟩
  · funext j
    change W j () = L () () * P j ()
    rw [he,mul_apply,Fintype.sum_unique,mul_comm]
  intro q hq h
  have he' : P.map (Int.castRingHom (ZMod q)) = 0 := by
    ext j k
    exact congrFun h j
  have h1 := hp q
  rw [he'] at h1
  have h10 := h1 (a₁ := (1 : Unit → ZMod q)) (a₂ := 0) (by rw [zero_mulVec,zero_mulVec])
  exact one_ne_zero (congrFun h10 ())

variable [Fintype ι] [DecidableEq ι] {y : ι → ℤ} {b : ℝ}

theorem FixedQuad.divide {A : Sample ι} {a : ℤ} (ha : a ≠ 0)
    (h : FixedQuad (realVec (a • y)) b (bits A)) :
    FixedQuad (realVec y) (b / (a:ℝ)^2) (bits A) := by
  have he := h.2
  rw [realVec_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at he
  refine ⟨h.1,?_⟩
  rw [eq_div_iff (pow_ne_zero _ (by exact_mod_cast ha : (a:ℝ) ≠ 0)),← he]
  ring

theorem det_ne_mod {A : Sample ι} (ha : (binary (ZMod q) A).det ≠ 0) :
    ((intBits A).det : ZMod q) ≠ 0 := by
  rw [← cast_binary,← RingHom.map_det] at ha
  exact ha

theorem fixed_common_target (q : ℕ) [Fact q.Prime] (y : ι → ℤ) (b : ℝ) :
    ∃ t : ZMod q, ∀ A, FixedQuad (realVec y) b (bits A) →
      (binary (ZMod q) A).det ≠ 0 →
        FixedQuad (fun i => (y i : ZMod q)) t (binary (ZMod q) A) := by
  by_cases h : ∃ B, FixedQuad (realVec y) b (bits B) ∧ (binary (ZMod q) B).det ≠ 0
  · obtain ⟨B,hB,hB'⟩ := h
    let v := fun i => (y i : ZMod q)
    let D := binary (ZMod q) (ι := ι)
    refine ⟨v ⬝ᵥ (D B)⁻¹ *ᵥ v,?_⟩
    intro A hA hA'
    refine ⟨hA',?_⟩
    have hc := congrArg (Int.castRingHom (ZMod q)) (numerator_cross hA hB)
    simp only [map_mul,Int.coe_castRingHom] at hc
    rw [cast_numerator A y hA',cast_numerator B y hB',mul_right_comm,
      mul_right_comm ((intBits B).det : ZMod q),
      mul_comm ((intBits B).det : ZMod q) ((intBits A).det : ZMod q)] at hc
    exact mul_left_cancel₀ (mul_ne_zero (det_ne_mod hA') (det_ne_mod hB')) hc
  exact ⟨0,fun A hA hA' => (h ⟨A,hA,hA'⟩).elim⟩

end Bernoulli
