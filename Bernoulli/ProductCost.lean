module

public import Bernoulli.CyclicLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Payment for the inner square at a product of two primes

The primes may coincide. The two field reductions use the very same
random matrix. The fourth moment suffices by the arithmetic-geometric
mean inequality.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q p m l : ℕ}

theorem zeros_count [NeZero q] (B : Matrix ι ι (ZMod q)) :
    (#(zerosIn B):ℝ) = ∑ v, ind (B *ᵥ v = 0) := by
  rw [sum_ind,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

noncomputable def jointCount (B : Matrix ι ι (ZMod q)) [NeZero q] : ℝ :=
  (#(zerosIn B):ℝ) * (#(zerosIn Bᵀ):ℝ)

theorem cyclic_both [NeZero q] :
    ∑ p : (ι → ZMod q) × (ι → ZMod q), bothCost p.1 p.2 =
      mean (fun u : LazySample ι 4 => jointCount (lazyMatrix q u)) := by
  let f := fun (p : (ι → ZMod q) × (ι → ZMod q)) (u : LazySample ι 4) =>
    ind (lazyMatrix q u *ᵥ p.2 = 0 ∧ (lazyMatrix q u)ᵀ *ᵥ p.1 = 0)
  simp only [bothCost,prob_eq_mean]
  rw [← mean_sum f]
  congr 1
  funext u
  rw [Fintype.sum_prod_type]
  simp only [f,ind_and,← sum_mul,← mul_sum,jointCount,zeros_count]

omit [Fintype ι] [DecidableEq ι] in
theorem map_lazyMatrix [NeZero q] [NeZero p] (f : ZMod q →+* ZMod p) (u : LazySample ι 4) :
    (lazyMatrix q u).map f = lazyMatrix p u := by
  ext i j
  simp [lazyMatrix,lazyStep,apply_ite f]

theorem joint_product [NeZero p] [NeZero q] (u : LazySample ι 4) :
    jointCount (lazyMatrix (p*q) u) ≤ jointCount (lazyMatrix q u) * jointCount (lazyMatrix p u) := by
  have h1 := zeros_mul (lazyMatrix (p*q) u)
  have h2 := zeros_mul (lazyMatrix (p*q) u)ᵀ
  rw [map_lazyMatrix,map_lazyMatrix] at h1
  change _ ≤ #(zerosIn ((lazyMatrix (p*q) u).map (rightMod p q))ᵀ) *
    #(zerosIn ((lazyMatrix (p*q) u).map (leftMod p q))ᵀ) at h2
  rw [map_lazyMatrix,map_lazyMatrix] at h2
  unfold jointCount
  rw [mul_mul_mul_comm (#(zerosIn (lazyMatrix q u)):ℝ)]
  exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2) (by positivity) (by positivity)

theorem joint_sq [Fact q.Prime] (u : LazySample ι 4) :
    jointCount (lazyMatrix q u)^2 = momentWeight (sampledSpan (ZMod q) lazyColumn u) := by
  simp only [jointCount,zeros_count,kernel_count,rank_transpose,momentWeight,lazy_codim,
    ← pow_add,← pow_mul]
  congr 1
  omega

theorem product_costed [Fact p.Prime] [Fact q.Prime] {m' : ℕ}
    (hp : FieldRange p m) (hq : FieldRange q m') (hl : 40000*m ≤ l) (hl' : 40000*m' ≤ l) :
    Costed (p*q) l := by
  intro κ _ _ he
  subst l
  rw [cyclic_both]
  let f := fun (u : LazySample κ 4) => momentWeight (sampledSpan (ZMod q) lazyColumn u)
  let g := fun (u : LazySample κ 4) => momentWeight (sampledSpan (ZMod p) lazyColumn u)
  have hm : ∀ u, jointCount (lazyMatrix (p*q) u) ≤ (f u + g u) * (1/2:ℝ) := by
    intro u
    refine (joint_product u).trans ?_
    unfold f g
    rw [← joint_sq,← joint_sq]
    nlinarith only [sq_nonneg (jointCount (lazyMatrix q u) - jointCount (lazyMatrix p u))]
  refine (mean_mono hm).trans ?_
  rw [mean_mul_const,mean_add]
  unfold f g
  linarith only [fourth_moment (ι := κ) hp hl,fourth_moment (ι := κ) hq hl']

end Bernoulli
