module

public import Bernoulli.SplitWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# From equal quadratic values to one linear equation
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- An inverse quadratic form takes a prescribed value on a shifted bit column. -/
def QuadHit (B : Matrix ι ι K) (t : ι → K) (a : K) (x : ι → Bool) : Prop :=
  B.det ≠ 0 ∧ (wordVec K x + t) ⬝ᵥ B⁻¹ *ᵥ (wordVec K x + t) = a

omit [DecidableEq ι] in
theorem equal_quad_linear {H : Matrix ι ι K} (hs : Hᵀ = H) (h2 : (2:K) ≠ 0)
    {x y t z : ι → K} (hd : x - y = z)
    (he : (x+t) ⬝ᵥ H *ᵥ (x+t) = (y+t) ⬝ᵥ H *ᵥ (y+t)) :
    x ⬝ᵥ H *ᵥ z = (z ⬝ᵥ H *ᵥ z) / 2 - t ⬝ᵥ H *ᵥ z := by
  have hz : y + t = (x+t) - z := by rw [← hd]; abel
  have hc : z ⬝ᵥ H *ᵥ (x+t) = (x+t) ⬝ᵥ H *ᵥ z := by
    nth_rw 1 [← hs]
    exact dotProduct_transpose_mulVec H z (x+t)
  rw [hz,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hc,
    add_dotProduct x t (H *ᵥ z)] at he
  rw [eq_sub_iff_add_eq,eq_div_iff h2]
  linear_combination he

theorem quad_pair_linear {B : Matrix ι ι K} (hs : Bᵀ = B) (h2 : (2:K) ≠ 0)
    {t : ι → K} {a : K} {S : Finset ι} {u v : S → Bool} {x : RestBits S}
    (hu : QuadHit B t a (joinBits S (x,u))) (hv : QuadHit B t a (joinBits S (x,v))) :
    wordVec K (joinBits S (x,u)) ⬝ᵥ B⁻¹ *ᵥ wordDiff K S u v =
      (wordDiff K S u v ⬝ᵥ B⁻¹ *ᵥ wordDiff K S u v) / 2 - t ⬝ᵥ B⁻¹ *ᵥ wordDiff K S u v :=
  equal_quad_linear (by rw [transpose_nonsing_inv,hs]) h2 (wordDiff_eq S x u v)
    (hu.2.trans hv.2.symm)

variable {q m : ℕ} [Fact q.Prime]

theorem quad_pair_bound (h : FieldRange q m) (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T)
    (t : ι → ZMod q) (a : ZMod q) (S : Finset ι) (u v : S → Bool) (hne : u ≠ v)
    (A : Sample ι) :
    prob (fun x : RestBits S =>
      QuadHit (binary (ZMod q) A + T) t a (joinBits S (x,u)) ∧
      QuadHit (binary (ZMod q) A + T) t a (joinBits S (x,v))) ≤
      ind (RichSolution m T (wordDiff (ZMod q) S u v) A) + (2:ℝ)^#S * (1/2:ℝ)^m := by
  let D := binary (ZMod q) A + T
  let z := wordDiff (ZMod q) S u v
  have hD : Dᵀ = D := by
    unfold D
    rw [transpose_add,hs]
    congr 1
    ext i j
    exact binary_symm _ _ _
  by_cases hr : RichSolution m T z A
  · rw [ind_of_true hr]
    exact (prob_le_one _).trans (le_add_of_nonneg_right (by positivity))
  rw [ind_of_false hr,zero_add]
  by_cases hd : D.det = 0
  · rw [prob_of_empty (fun _ e => e.1.1 hd)]
    positivity
  let w := D⁻¹ *ᵥ z
  have he : D *ᵥ w = z := by
    unfold w
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,mulVec_zero] at he
    exact wordDiff_ne S hne he.symm
  have hn : ¬Rich m w := fun h0 => hr ⟨w,hw,h0,he⟩
  let b := (z ⬝ᵥ w) / 2 - t ⬝ᵥ w
  refine le_trans ?_ ((atom_slice S u w b).trans
    (mul_le_mul_of_nonneg_left (atom_le_of_not_rich hn b) (by positivity)))
  exact prob_mono fun _ e => quad_pair_linear hD h.two_ne e.1 e.2

end Bernoulli
