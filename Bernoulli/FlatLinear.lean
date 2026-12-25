module

public import Bernoulli.Peaked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nearly uniform dot products

The estimate holds after freezing any small set of bits.
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem char_mean_re (x : ZMod q) :
    mean (fun r : ZMod q => (stdAddChar (r*x)).re) = ind (x = 0) := by
  rw [← cmean_re (fun r => stdAddChar (r*x)),char_mean,Complex.ofReal_re]

/-- Uniformity from a bound on all nonconstant Fourier coefficients. -/
theorem fourier_uniform {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod q)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ r : ZMod q, r ≠ 0 → ‖cmean (fun x => stdAddChar (r * X x))‖ ≤ δ) (a : ZMod q) :
    |prob (fun x => X x = a) - 1 / (q:ℝ)| ≤ δ := by
  let f := fun x (r : ZMod q) => (stdAddChar (r * (X x - a))).re
  have h (x : Ω) : ind (X x = a) = mean (f x) := by
    unfold f
    rw [char_mean_re,sub_eq_zero]
  let g := fun r : ZMod q => mean (fun x => f x r) - ind (r = 0)
  have hg (r : ZMod q) : |g r| ≤ δ := by
    by_cases hr : r = 0
    · simp [g,f,hr,mean_const,hδ]
    let c := stdAddChar (-(r*a))
    let F := fun x => stdAddChar (r * X x)
    have hF (x : Ω) : f x r = (c * F x).re := by
      unfold f c F
      rw [mul_sub,sub_eq_add_neg,add_comm,AddChar.map_add_eq_mul]
    unfold g
    rw [ind_of_false hr,sub_zero]
    simp_rw [hF]
    rw [← cmean_re (fun x => c * F x),cmean_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,show ‖c‖ = 1 from char_norm _,one_mul]
    exact hf r hr
  have he : mean g = prob (fun x => X x = a) - 1 / (q:ℝ) := by
    have hz : mean (fun r : ZMod q => ind (r = 0)) = 1 / (q:ℝ) := by
      rw [← prob_eq_mean]
      simpa [eq_comm,Nat.card_eq_fintype_card] using prob_fixed (0 : ZMod q)
    rw [prob_eq_mean]
    simp_rw [h]
    rw [mean_comm f,← hz]
    simp only [mean,g,sum_sub_distrib,sub_div]
  rw [← he,abs_le]
  constructor
  · exact (mean_const (-δ)).symm.le.trans (mean_mono fun r => (abs_le.mp (hg r)).1)
  · exact (mean_mono fun r => (abs_le.mp (hg r)).2).trans_eq (mean_const δ)

theorem rest_product {v : ι → ZMod q} (hv : ¬Resonant v) (S : Finset ι)
    {k : ℕ} (hk : (#S + k) * smoothPower ≤ Fintype.card ι)
    {r : ZMod q} (hr : r ≠ 0) :
    ∏ i ∈ Sᶜ, fast (r * v i) ≤ (1/2:ℝ)^k := by
  by_contra! h
  have hl : ∏ _i ∈ S, (1/2:ℝ) ≤ ∏ i ∈ S, fast (r * v i) := by
    refine prod_le_prod₀ (fun _ _ => by norm_num) ?_
    intro i _
    unfold fast multiplier
    linarith only [(char_bounds (r * v i)).1]
  rw [prod_const] at hl
  apply hv
  refine ⟨r,hr,?_⟩
  rw [Peaked]
  simp only [Pi.smul_apply,smul_eq_mul,prod_pow,← prod_mul_prod_compl S (fun i => fast (r * v i))]
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans ?_
  rw [pow_mul,pow_add]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hl h.le (by positivity)
    (prod_nonneg fun _ _ => (fast_range _).1)) _

theorem linear_uniform {v : ι → ZMod q} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ r : ZMod q, r ≠ 0 → ∏ i, fast (r * v i) ≤ δ) (a : ZMod q) :
    |prob (fun x => wordVec (ZMod q) x ⬝ᵥ v = a) - 1 / (q:ℝ)| ≤ δ := by
  apply fourier_uniform _ hδ _ a
  intro r hr
  have he (x : ι → Bool) : r * (wordVec (ZMod q) x ⬝ᵥ v) =
      ∑ i, (r * v i) * fieldBit (x i) := by
    rw [word_dot,walk,mul_sum]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp [fieldBit]
  simp_rw [he]
  exact (bit_transform (fun i => r * v i)).trans (hv r hr)

theorem linear_slice_uniform {v : ι → ZMod q} (hv : ¬Resonant v) (S : Finset ι)
    {k : ℕ} (hk : (#S + k) * smoothPower ≤ Fintype.card ι)
    (u : S → Bool) (a : ZMod q) :
    |prob (fun x : RestBits S => wordVec (ZMod q) (joinBits S (x,u)) ⬝ᵥ v = a) -
      1 / (q:ℝ)| ≤ (1/2:ℝ)^k := by
  let t := ∑ i : S, pick (v i.val) (u i)
  let w := fun i : {i // i ∉ S} => v i.val
  have he (x : RestBits S) :
      wordVec (ZMod q) (joinBits S (x,u)) ⬝ᵥ v = a ↔ wordVec (ZMod q) x ⬝ᵥ w = a - t := by
    rw [word_dot,word_dot,eq_sub_iff_add_eq,add_comm,walk,← sum_add_sum_compl S]
    have hl : ∑ i ∈ S, pick (v i) (joinBits S (x,u) i) = t := by
      unfold t
      rw [sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)
        (fun i => pick (v i) (joinBits S (x,u) i))]
      apply sum_congr rfl
      intro i _
      simp [join_apply,i.property]
    have hr : ∑ i ∈ Sᶜ, pick (v i) (joinBits S (x,u) i) = walk w univ x := by
      rw [sum_subtype Sᶜ (p := fun i => i ∉ S) (fun _ => mem_compl),walk]
      apply sum_congr rfl
      intro i _
      simp [join_apply,i.property,w]
    rw [hl,hr]
  simp_rw [he]
  refine linear_uniform (by positivity) (fun r hr => ?_) _
  have h := rest_product hv S hk hr
  rw [prod_subtype Sᶜ (p := fun i => i ∉ S) (fun _ => mem_compl)] at h
  exact h

end Bernoulli
