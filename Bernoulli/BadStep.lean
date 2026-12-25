module

public import Bernoulli.FieldBorder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Probability of a singular step without a drop in corank

The diagonal may be fixed. On an invertible core use the quadratic
form. Otherwise a new column that fails to lower the corank must pair
to zero with every old null vector.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m k : ℕ} [Fact q.Prime]

def BadStep (B : Matrix ι ι (ZMod q)) (t : ι → ZMod q) (a : ZMod q) (x : ι → Bool) : Prop :=
  let D := augment B (wordVec (ZMod q) x + t) a
  0 < defect D ∧ defect B ≤ defect D

theorem singular_step (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T)
    (t : ι → ZMod q) (a : ZMod q) (A : Sample ι) (m : ℕ) :
    prob (fun x => (binary (ZMod q) A + T).det = 0 ∧ BadStep (binary (ZMod q) A + T) t a x) ≤
      ind (RichSolution m T 0 A) + (1/2:ℝ)^m := by
  let B := binary (ZMod q) A + T
  have hB : Bᵀ = B := by
    unfold B
    rw [transpose_add,hs]
    congr 1
    ext i j
    exact binary_symm _ _ _
  by_cases hr : RichSolution m T 0 A
  · rw [ind_of_true hr]
    exact (prob_le_one _).trans (le_add_of_nonneg_right (by positivity))
  rw [ind_of_false hr,zero_add]
  by_cases hd : B.det = 0
  · obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hd
    have hn : ¬Rich m v := fun h => hr ⟨v,hv,h,he⟩
    refine le_trans ?_ (atom_le_of_not_rich hn (-(t ⬝ᵥ v)))
    apply prob_mono
    intro x hx
    by_contra h
    have hy : (wordVec (ZMod q) x + t) ⬝ᵥ v ≠ 0 := by
      rw [add_dotProduct,word_dot,ne_eq,add_eq_zero_iff_eq_neg]
      exact h
    exact (not_lt.mpr hx.2.2) (augment_drop hB he hy a)
  rw [prob_of_empty (fun _ hx => hd hx.1)]
  positivity

theorem step_prob_bound (h : FieldRange q m) (hn : 2 * seedSize m ≤ Fintype.card ι / 128)
    (hk : 4*k ≤ m) (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q) :
    prob (fun p : Sample ι × (ι → Bool) => BadStep (binary (ZMod q) p.1 + T) t a p.2) ≤
      5 * (1/2:ℝ)^k := by
  let D := fun A => binary (ZMod q) A + T
  let P := fun A x => (D A).det = 0 ∧ BadStep (D A) t a x
  let Q := fun A x => QuadHit (D A) t a x
  have h1 : prob (fun p : Sample ι × (ι → Bool) => P p.1 p.2) ≤
      (3/5:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι + (1/2:ℝ)^m := by
    rw [prob_prod P]
    refine (mean_mono (fun A => singular_step T hs t a A m)).trans ?_
    rw [mean_add,mean_const,← prob_eq_mean]
    exact add_le_add (rich_solution_bound h hn T 0) le_rfl
  have hu : prob (fun p : Sample ι × (ι → Bool) => BadStep (D p.1) t a p.2) ≤
      prob (fun p : Sample ι × (ι → Bool) => P p.1 p.2 ∨ Q p.1 p.2) := by
    apply prob_mono
    rintro ⟨A,x⟩ hx
    by_cases hd : (D A).det = 0
    · exact Or.inl ⟨hd,hx⟩
    right
    have he := defect_pos.mp hx.1
    rw [augment_det hd,mul_eq_zero,sub_eq_zero] at he
    exact ⟨hd,(he.resolve_left hd).symm⟩
  refine ((hu.trans (prob_or_le _ _)).trans
    (add_le_add h1 (shifted_quad_bound h hn hk T hs t a))).trans ?_
  have hn' : 2*k ≤ Fintype.card ι := by unfold seedSize batch at hn; omega
  have h3 : (3/5:ℝ)^Fintype.card ι ≤ (1/2:ℝ)^k := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) hn').trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : (1/4:ℝ)^Fintype.card ι ≤ (1/2:ℝ)^k :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1/2) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have h5 : (1/2:ℝ)^m ≤ (1/2:ℝ)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith only [h3,h4,h5]

end Bernoulli
