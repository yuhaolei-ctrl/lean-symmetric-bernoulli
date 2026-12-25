module

public import Bernoulli.MixRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A transition estimate for any event on the old core
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Sum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m k : ℕ} [Fact q.Prime]

omit [DecidableEq ι] in
theorem defect_augment_le {K : Type} [Field K] (B : Matrix ι ι K) (y : ι → K) (a : K) :
    defect (augment B y a) ≤ defect B + 1 := by
  have h := (augment B y a).rank_submatrix_le (inr : ι → Unit ⊕ ι) (inr : ι → Unit ⊕ ι)
  change B.rank ≤ (augment B y a).rank at h
  have he := rank_defect (augment B y a)
  rw [Fintype.card_sum,Fintype.card_unit] at he
  have := rank_defect B
  omega

theorem singular_core_test (h : MixRange q m k (Fintype.card ι))
    (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q)
    (A : Sample ι) {E : Prop} (hE : E → (binary (ZMod q) A + T).det = 0) :
    prob (fun x => E ∧ BadStep (binary (ZMod q) A + T) t a x) ≤
      ind E / (q:ℝ) + (ind (ResonantSolution T 0 A) + (1/2:ℝ)^k) := by
  let B := binary (ZMod q) A + T
  have hB : Bᵀ = B := by
    unfold B
    rw [transpose_add,hs]
    congr 1
    ext i j
    exact binary_symm _ _ _
  by_cases he : E
  · rw [ind_of_true he]
    by_cases hr : ResonantSolution T 0 A
    · rw [ind_of_true hr]
      exact (prob_le_one _).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ (1/2:ℝ)^k)).trans
        (le_add_of_nonneg_left (by positivity)))
    rw [ind_of_false hr,zero_add]
    obtain ⟨v,hv,hz⟩ := exists_mulVec_eq_zero_iff.mpr (hE he)
    have hn : ¬Resonant v := fun h0 => hr ⟨v,hv,h0,hz⟩
    refine le_trans ?_ (sub_le_iff_le_add'.mp (abs_le.mp (dot_uniform h hn (-(t ⬝ᵥ v)))).2)
    apply prob_mono
    intro x hx
    by_contra hy
    have hne : (wordVec (ZMod q) x + t) ⬝ᵥ v ≠ 0 := by
      rw [add_dotProduct,ne_eq,add_eq_zero_iff_eq_neg]
      exact hy
    exact (not_lt.mpr hx.2.2) (augment_drop hB hz hne a)
  · rw [prob_of_empty (fun _ e => he e.1)]
    exact add_nonneg (div_nonneg (ind_nonneg _) (by positivity))
      (add_nonneg (ind_nonneg _) (by positivity))

theorem step_on_singular (h : MixRange q m k (Fintype.card ι))
    (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q)
    (E : Sample ι → Prop) (hE : ∀ A, E A → (binary (ZMod q) A + T).det = 0) :
    prob (fun p : Sample ι × (ι → Bool) => E p.1 ∧ BadStep (binary (ZMod q) p.1 + T) t a p.2) ≤
      prob E / (q:ℝ) + 3*(1/2:ℝ)^k := by
  rw [prob_prod (fun A x => E A ∧ BadStep (binary (ZMod q) A + T) t a x)]
  refine (mean_mono fun A => singular_core_test h T hs t a A (hE A)).trans ?_
  rw [mean_add,mean_add,mean_div,mean_const,← prob_eq_mean,← prob_eq_mean]
  have he := (resonant_solution_bound h.field h.large h.seeds T 0).trans (resonance_arith h)
  have hk : (1/2:ℝ)^(2*k) ≤ (1/2)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith only [he,hk]

theorem step_on_any (h : MixRange q m k (Fintype.card ι))
    (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q)
    (E : Sample ι → Prop) :
    prob (fun p : Sample ι × (ι → Bool) => E p.1 ∧ BadStep (binary (ZMod q) p.1 + T) t a p.2) ≤
      prob E / (q:ℝ) + 5*(1/2:ℝ)^k := by
  let D := fun A => binary (ZMod q) A + T
  let U := fun A => E A ∧ (D A).det = 0
  let V := fun A => E A ∧ ¬ (D A).det = 0
  have hu := step_on_singular h T hs t a U (fun _ he => he.2)
  have hv := (abs_le.mp (shifted_quad_uniform h T hs t a V (fun _ he => he.2))).2
  have he : prob E = prob U + prob V := prob_split E (fun A => (D A).det = 0)
  refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add hu (sub_le_iff_le_add'.mp hv)) |>.trans ?_)
  · apply prob_mono
    rintro ⟨A,x⟩ ⟨ha,hx⟩
    by_cases hd : (D A).det = 0
    · exact Or.inl ⟨⟨ha,hd⟩,hx⟩
    have hz := defect_pos.mp hx.1
    rw [augment_det hd,mul_eq_zero,sub_eq_zero] at hz
    exact Or.inr ⟨⟨ha,hd⟩,(hz.resolve_left hd).symm⟩
  rw [he,add_div]
  linarith

end Bernoulli
