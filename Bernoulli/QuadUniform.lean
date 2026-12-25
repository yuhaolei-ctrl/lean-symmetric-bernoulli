module

public import Bernoulli.UniformVariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniformity of inverse quadratic forms over cyclic rings

The tested event on the core is arbitrary. In particular it may
depend on the entire matrix over the integers.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ℕ} [NeZero q]

noncomputable def modQuad (B : Matrix ι ι (ZMod q)) (t : ι → ZMod q)
    (x : ι → Bool) : ZMod q :=
  (wordVec (ZMod q) x + t) ⬝ᵥ B⁻¹ *ᵥ (wordVec (ZMod q) x + t)

omit [DecidableEq ι] in
theorem equal_quad_unit {K : Type} [CommRing K] {H : Matrix ι ι K}
    (hs : Hᵀ = H) {e : K} (he : e * 2 = 1)
    {x y t z : ι → K} (hd : x - y = z)
    (hq : (x+t) ⬝ᵥ H *ᵥ (x+t) = (y+t) ⬝ᵥ H *ᵥ (y+t)) :
    x ⬝ᵥ H *ᵥ z = e * (z ⬝ᵥ H *ᵥ z) - t ⬝ᵥ H *ᵥ z := by
  have hz : y + t = (x+t) - z := by rw [← hd]; abel
  have hc : z ⬝ᵥ H *ᵥ (x+t) = (x+t) ⬝ᵥ H *ᵥ z := by
    nth_rw 1 [← hs]
    exact dotProduct_transpose_mulVec H z (x+t)
  rw [hz,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hc] at hq
  have h2 : ((2:K) * ((x+t) ⬝ᵥ H *ᵥ z)) = z ⬝ᵥ H *ᵥ z := by linear_combination hq
  rw [eq_sub_iff_add_eq,← add_dotProduct,← h2,← mul_assoc,he,one_mul]

theorem quad_pair_uniform (h : IsUnit (2:ZMod q)) (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T)
    (t : ι → ZMod q) (S : Finset ι) (u v : S → Bool) (hne : wordDiff (ZMod q) S u v ≠ 0)
    (hk : (#S+k) * smoothPower ≤ Fintype.card ι) (A : Sample ι)
    {E : Prop} (hE : E → IsUnit (binary (ZMod q) A + T).det) :
    prob (fun x : RestBits S => E ∧
      modQuad (binary (ZMod q) A + T) t (joinBits S (x,u)) =
      modQuad (binary (ZMod q) A + T) t (joinBits S (x,v))) ≤
      ind E / (q:ℝ) + (ind (ResonantSolution T (wordDiff (ZMod q) S u v) A) + (1/2:ℝ)^k) := by
  let D := binary (ZMod q) A + T
  let z := wordDiff (ZMod q) S u v
  have hD : Dᵀ = D := by
    unfold D
    rw [transpose_add,hs]
    congr 1
    ext i j
    exact binary_symm _ _ _
  by_cases he : E
  · rw [ind_of_true he]
    by_cases hr : ResonantSolution T z A
    · rw [ind_of_true hr]
      exact (prob_le_one _).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ (1/2:ℝ)^k)).trans
        (le_add_of_nonneg_left (by positivity)))
    rw [ind_of_false hr,zero_add]
    let w := D⁻¹ *ᵥ z
    have hw : D *ᵥ w = z := by
      unfold w
      rw [mulVec_mulVec,mul_nonsing_inv _ (hE he),one_mulVec]
    have hne' : w ≠ 0 := by
      intro h0
      rw [h0,mulVec_zero] at hw
      exact hne hw.symm
    have hn : ¬ Resonant w := fun hw' => hr ⟨w,hne',hw',hw⟩
    obtain ⟨e,he'⟩ : ∃ e : ZMod q, e * 2 = 1 := ⟨_,ZMod.inv_mul_of_unit 2 h⟩
    let b := e * (z ⬝ᵥ w) - t ⬝ᵥ w
    refine le_trans ?_ (sub_le_iff_le_add'.mp (abs_le.mp (linear_slice_uniform hn S hk u b)).2)
    exact prob_mono fun x hx => equal_quad_unit (H := D⁻¹) (t := t)
      (by rw [transpose_nonsing_inv,hD]) he' (wordDiff_eq S x u v) hx.2
  · rw [prob_of_empty (fun _ e => he e.1)]
    exact add_nonneg (div_nonneg (ind_nonneg _) (by positivity))
      (add_nonneg (ind_nonneg _) (by positivity))

theorem cyclic_quad_variance (h : IsUnit (2:ZMod q))
    (hk : (2*k+2*k) * smoothPower ≤ Fintype.card ι)
    (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q)
    (E : Sample ι → Prop) (hE : ∀ A, E A → IsUnit (binary (ZMod q) A + T).det)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ (S : Finset ι) (u v : S → Bool), u ≠ v →
      wordDiff (ZMod q) S u v ≠ 0 ∧ prob (ResonantSolution T (wordDiff (ZMod q) S u v)) ≤ δ) :
    (prob (fun p : Sample ι × (ι → Bool) =>
      E p.1 ∧ modQuad (binary (ZMod q) p.1 + T) t p.2 = a) - prob E / (q:ℝ))^2 ≤
      1 / (2:ℝ)^(2*k) + (δ + (1/2:ℝ)^(2*k)) := by
  have hle := (Nat.le_mul_of_pos_right _ smoothPower_pos).trans hk
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show 2*k ≤ #(univ : Finset ι) by rw [card_univ]; omega)
  let P := fun (A : Sample ι) x => E A ∧ modQuad (binary (ZMod q) A + T) t x = a
  let Q := fun y : Sample ι × RestBits S => E y.1
  let f := fun (y : Sample ι × RestBits S) (u : S → Bool) =>
    modQuad (binary (ZMod q) y.1 + T) t (joinBits S (y.2,u))
  have hQ : prob Q = prob E := by
    rw [prob_prod (fun A (_ : RestBits S) => E A)]
    simp only [prob_eq_mean,mean_const]
  have he : (Nat.card (S → Bool) : ℝ) = 2^(2*k) := by
    simp [Nat.card_eq_fintype_card,hS]
  have hq' : (Nat.card (ZMod q):ℝ) = q := by rw [Nat.card_eq_fintype_card,ZMod.card]
  rw [prob_split_word S P,← hQ,← he,← hq']
  apply centered_decouple_bound Q f a (by positivity)
  intro u v huv
  rw [hQ,hq',prob_prod (fun A x => E A ∧ f (A,x) u = f (A,x) v)]
  refine (mean_mono (fun A => quad_pair_uniform h T hs t S u v (hb S u v huv).1
    (k := 2*k) (by rw [hS]; exact hk) A (hE A))).trans ?_
  rw [mean_add,mean_add,mean_div,mean_const,← prob_eq_mean,← prob_eq_mean]
  exact add_le_add le_rfl (add_le_add (hb S u v huv).2 le_rfl)

theorem shifted_quad_variance {q m : ℕ} [Fact q.Prime] (h : FieldRange q m) (hq : 65536 ≤ q)
    (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (hk : (2*k+2*k) * smoothPower ≤ Fintype.card ι)
    (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q)
    (E : Sample ι → Prop) (hE : ∀ A, E A → (binary (ZMod q) A + T).det ≠ 0) :
    (prob (fun p : Sample ι × (ι → Bool) =>
      E p.1 ∧ modQuad (binary (ZMod q) p.1 + T) t p.2 = a) - prob E / (q:ℝ))^2 ≤
      1 / (2:ℝ)^(2*k) + ((q:ℝ) * ((3/5:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι) +
        (1/2:ℝ)^(2*k)) := by
  exact cyclic_quad_variance (isUnit_iff_ne_zero.mpr h.two_ne) hk T hs t a E
    (fun A he => isUnit_iff_ne_zero.mpr (hE A he)) (by positivity)
    (fun S _ _ huv => ⟨wordDiff_ne S huv,resonant_solution_bound h hq hn T _⟩)

end Bernoulli
