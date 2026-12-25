module

public import Bernoulli.ProductPeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic mixing modulo a product of two primes

Frequencies vanishing after one projection give a character on the
other prime field. The remaining frequencies preserve both projections
of a primitive word difference.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {p q m l k n : ℕ} [Fact p.Prime] [Fact q.Prime]

omit [Fact q.Prime] in
theorem PairRange.mix (h : PairRange p q m l k n) : MixRange (p*q) (m+l) k n := by
  refine ⟨⟨Nat.add_pos_left h.left.field.1 _,?_,h.size⟩,
    h.right.large.trans (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos),
    h.seeds,h.left.smooth,h.slack⟩
  rw [mul_add,pow_add]
  exact Nat.mul_le_mul h.left.field.2.1 h.right.field.2.1

theorem PairRange.unit_two (h : PairRange p q m l k n) : IsUnit (2:ZMod (p*q)) :=
  product_unit (by rw [map_ofNat]; exact h.left.field.two_ne)
    (by rw [map_ofNat]; exact h.right.field.two_ne)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem project_diff {a b : ℕ} (f : ZMod a →+* ZMod b)
    (S : Finset ι) (u v : S → Bool) :
    f ∘ wordDiff (ZMod a) S u v = wordDiff (ZMod b) S u v := by
  have hw (x : ι → Bool) (i : ι) : f (wordVec (ZMod a) x i) = wordVec (ZMod b) x i := by
    rw [wordVec_apply,wordVec_apply]
    cases x i <;> simp
  funext i
  simp only [Function.comp_apply,wordDiff,Pi.sub_apply,map_sub,hw]

omit [Fintype ι] [DecidableEq ι] in
theorem project_smul_ne {a b : ℕ} [Fact b.Prime] (f : ZMod a →+* ZMod b)
    {r : ZMod a} (hr : f r ≠ 0) {v : ι → ZMod a} (hv : f ∘ v ≠ 0) :
    f ∘ (r • v) ≠ 0 := by
  have he : f ∘ (r • v) = f r • (f ∘ v) := by
    funext i
    simp
  rw [he]
  exact smul_ne_zero hr hv

omit [DecidableEq ι] in
theorem projected_nonzero {a b : ℕ} (f : ZMod a →+* ZMod b)
    {T : Matrix ι ι (ZMod a)} {A : Sample ι} {v z : ι → ZMod a}
    (he : (binary (ZMod a) A + T) *ᵥ v = z) (hz : f ∘ z ≠ 0) : f ∘ v ≠ 0 := by
  intro hv
  have h := project_solution f he
  rw [hv,mulVec_zero] at h
  exact hz h.symm

theorem product_resonance (h : PairRange p q m l k (Fintype.card ι))
    (T : Matrix ι ι (ZMod (p*q))) (z : ι → ZMod (p*q))
    (hz : leftMod p q ∘ z ≠ 0) (hz' : rightMod p q ∘ z ≠ 0) :
    prob (ResonantSolution T z) ≤ 8*(1/2:ℝ)^(2*k) := by
  let f := leftMod p q
  let g := rightMod p q
  have hf := (resonant_solution_bound h.left.field h.left.large h.left.seeds
    (T.map f) (f ∘ z)).trans (resonance_arith h.left)
  have hg := (resonant_solution_bound h.right.field h.right.large h.right.seeds
    (T.map g) (g ∘ z)).trans (resonance_arith h.right)
  have hu : prob (fun A => ∃ r ∈ (univ : Finset (ZMod (p*q))), PairPeak T (r • z) A) ≤
      4*(1/2:ℝ)^(2*k) := by
    refine (prob_union_le_sum univ (fun r => PairPeak T (r • z))).trans ?_
    refine (sum_le_sum fun r _ => product_peak h T (r • z)).trans ?_
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have hh : (0:ℝ) ≤ ((p*q:ℕ):ℝ) * (1/4:ℝ)^Fintype.card ι := by positivity
    linarith only [resonance_arith h.mix,hh]
  refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add hf ((prob_or_le _ _).trans
    (add_le_add hg hu))) |>.trans_eq (by ring))
  apply prob_mono
  rintro A ⟨v,_,⟨r,hr,hp⟩,he⟩
  have hv := projected_nonzero f he hz
  have hw := projected_nonzero g he hz'
  by_cases h1 : g r = 0
  · exact Or.inl ⟨_,hv,peaked_left hr h1 hp,project_solution f he⟩
  by_cases h2 : f r = 0
  · exact Or.inr (Or.inl ⟨_,hw,peaked_right hr h2 hp,project_solution g he⟩)
  exact Or.inr (Or.inr ⟨r,mem_univ _,r • v,project_smul_ne f h2 hv,
    project_smul_ne g h1 hw,hp,by rw [mulVec_smul,he]⟩)

theorem product_quad_uniform (h : PairRange p q m l k (Fintype.card ι))
    (T : Matrix ι ι (ZMod (p*q))) (hs : Tᵀ = T) (t : ι → ZMod (p*q)) (a : ZMod (p*q))
    (E : Sample ι → Prop) (hE : ∀ A, E A → IsUnit (binary (ZMod (p*q)) A + T).det) :
    |prob (fun x : Sample ι × (ι → Bool) =>
      E x.1 ∧ modQuad (binary (ZMod (p*q)) x.1 + T) t x.2 = a) -
      prob E / ((p*q:ℕ):ℝ)| ≤ 4*(1/2:ℝ)^k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (cyclic_quad_variance h.unit_two h.mix.smooth T hs t a E hE
    (δ := 8*(1/2:ℝ)^(2*k)) (by positivity) ?_).trans ?_
  · intro S u v he
    have hf : leftMod p q ∘ wordDiff (ZMod (p*q)) S u v ≠ 0 := by
      rw [project_diff]
      exact wordDiff_ne S he
    have hg : rightMod p q ∘ wordDiff (ZMod (p*q)) S u v ≠ 0 := by
      rw [project_diff]
      exact wordDiff_ne S he
    refine ⟨?_,product_resonance h T _ hf hg⟩
    intro h0
    rw [h0] at hf
    exact hf (funext fun i => map_zero _)
  rw [← one_div_pow,mul_pow,← pow_mul,mul_comm k 2]
  linarith only [show (0:ℝ) ≤ (1/2:ℝ)^(2*k) by positivity]

end Bernoulli
