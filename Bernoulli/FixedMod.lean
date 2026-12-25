module

public import Bernoulli.FixedQuad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bound for a fixed input over the prime field
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {q m n k : ℕ} [Fact q.Prime]

theorem fixed_mod_bound (h : FieldRange q m) (hn : 2 * seedSize m ≤ (n/2)/128)
    (hk : 4*k ≤ m) {y : Fin (n+1) → ZMod q} (hy : y ≠ 0) (b : ZMod q) :
    prob (fun A => FixedQuad y b (binary (ZMod q) A)) ≤
      ((n+1:ℕ):ℝ) * (5 * (1/2:ℝ)^k) := by
  by_cases hb : b = 0
  · subst b
    obtain ⟨W,hw,hz,hs⟩ := hyperplane_basis (Fintype.card_fin (n+1)) hy
    obtain ⟨e,he⟩ := full_minor hw
    have ht (T : Matrix (Fin n) (Fin n) (ZMod q)) (hs : Tᵀ = T) :
        prob (fun A => 1 ≤ defect (binary (ZMod q) A + T)) ≤ n * (5 * (1/2:ℝ)^k) :=
      (prob_mono (fun _ ha => defect_pos.mp ha)).trans (shifted_singular_mod h hn hk T hs)
    refine le_trans ?_ ((compression_mod W e he ht).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (by positivity)))
    exact prob_mono fun _ ha => defect_pos.mpr (ha.plane hy hz hs)
  let T := -(b⁻¹ • vecMulVec y y)
  have ht : Tᵀ = T := by
    unfold T
    rw [transpose_neg,transpose_smul,transpose_vecMulVec]
  refine le_trans ?_ (shifted_singular_mod h (by omega) hk T ht)
  exact prob_mono fun _ ha => ha.shift hy hb

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

def quadNumerator (A : Sample ι) (y : ι → ℤ) : ℤ :=
  let D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := fromBlocks 0
    (of fun _ i => y i) (of fun i _ => y i) (intBits A)
  (-D.det)

theorem cast_numerator (A : Sample ι) (y : ι → ℤ) (h : (binary K A).det ≠ 0) :
    (quadNumerator A y : K) =
      ((intBits A).det : K) * ((fun i => (y i : K)) ⬝ᵥ
        (binary K A)⁻¹ *ᵥ (fun i => (y i : K))) := by
  let f := Int.castRingHom K
  let D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := fromBlocks 0
    (of fun _ i => y i) (of fun i _ => y i) (intBits A)
  have hf : f.mapMatrix (intBits A) = binary K A := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,f,Int.coe_castRingHom,
      intBits,Matrix.of_apply,binary_apply]
    cases A s(i,j) <;> simp
  have he : f.mapMatrix D = augment (binary K A) (fun i => (y i : K)) 0 := by
    rw [← hf]
    ext i j
    cases i <;> cases j <;> first | rfl | exact map_zero f
  change f (-D.det) = f (intBits A).det * _
  rw [map_neg,RingHom.map_det,RingHom.map_det,hf,he,augment_det h,zero_sub,mul_neg,neg_neg]

theorem numerator_real {A : Sample ι} {y : ι → ℤ} {b : ℝ} (h : FixedQuad (realVec y) b (bits A)) :
    (quadNumerator A y : ℝ) = ((intBits A).det : ℝ) * b := by
  have he : binary ℝ A = bits A := by
    ext i j
    rw [binary_apply,bits_apply]
    cases A s(i,j) <;> rfl
  rw [cast_numerator A y (by rw [he]; exact h.1),he,← h.2]
  rfl

theorem numerator_cross {A B : Sample ι} {y : ι → ℤ} {b : ℝ}
    (ha : FixedQuad (realVec y) b (bits A)) (hb : FixedQuad (realVec y) b (bits B)) :
    quadNumerator A y * (intBits B).det = quadNumerator B y * (intBits A).det := by
  have he : (quadNumerator A y : ℝ) * (intBits B).det =
      (quadNumerator B y : ℝ) * (intBits A).det := by
    rw [numerator_real ha,numerator_real hb]
    ring
  exact_mod_cast he

end Bernoulli
