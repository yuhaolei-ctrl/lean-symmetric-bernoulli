module

public import Bernoulli.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both kernels of a lazy matrix

The left and right kernels can be tested on the same sample. Their
cardinalities agree for each realization by rank-nullity and transpose
invariance of rank.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Module

variable {q m : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def lazyMatrix (q : ℕ) [NeZero q] (u : LazySample ι 4) : Matrix ι ι (ZMod q) :=
  Matrix.of fun i j => lazyStep (u i j)

/-- Cost of both null-vector conditions for a single matrix. -/
noncomputable def bothCost {q : ℕ} [NeZero q] (x y : ι → ZMod q) : ℝ :=
  prob fun u => lazyMatrix q u *ᵥ y = 0 ∧ (lazyMatrix q u)ᵀ *ᵥ x = 0

theorem kernel_count (M : Matrix ι ι (ZMod q)) :
    ∑ x : ι → ZMod q, ind (M *ᵥ x = 0) =
      (q:ℝ) ^ (Fintype.card ι - M.rank) := by
  rw [sum_ind]
  let W := LinearMap.ker M.mulVecLin
  have hd : M.rank + finrank (ZMod q) W = Fintype.card ι :=
    M.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi _)
  have he : Nat.card W = q ^ finrank (ZMod q) W := by
    rw [Nat.card_congr (finBasis (ZMod q) W).equivFun.toEquiv,Nat.card_fun,
      Nat.card_eq_fintype_card (α := ZMod q),ZMod.card,Nat.card_fin]
  change (Nat.card W : ℝ) = _
  rw [he,Nat.cast_pow,show Fintype.card ι - M.rank = finrank (ZMod q) W by omega]

omit [DecidableEq ι] in
theorem lazy_codim (u : LazySample ι 4) :
    codim (sampledSpan (ZMod q) lazyColumn u) =
      Fintype.card ι - (lazyMatrix q u).rank := by
  have hd := codim_add_dim (sampledSpan (ZMod q) lazyColumn u)
  have he : (lazyMatrix q u).rank = finrank (ZMod q) (sampledSpan (ZMod q) lazyColumn u) :=
    (lazyMatrix q u).rank_eq_finrank_span_row
  rw [he]
  exact (Nat.sub_eq_of_eq_add hd.symm).symm

theorem both_sum_exact :
    ∑ p : (ι → ZMod q) × (ι → ZMod q), bothCost p.1 p.2 =
      mean (fun u : LazySample ι 4 => (q:ℝ)^(2*codim (sampledSpan (ZMod q) lazyColumn u))) := by
  let f := fun (p : (ι → ZMod q) × (ι → ZMod q)) (u : LazySample ι 4) =>
    ind (lazyMatrix q u *ᵥ p.2 = 0 ∧ (lazyMatrix q u)ᵀ *ᵥ p.1 = 0)
  simp only [bothCost,prob_eq_mean]
  rw [← mean_sum f]
  congr 1
  funext u
  rw [Fintype.sum_prod_type]
  simp only [f,ind_and,← sum_mul,← mul_sum,kernel_count,rank_transpose,lazy_codim,
    two_mul,pow_add]

theorem both_sum_bound (h : FieldRange q m) (hn : 40000*m ≤ Fintype.card ι) :
    ∑ p : (ι → ZMod q) × (ι → ZMod q), bothCost p.1 p.2 ≤ 2 * 4^Fintype.card ι := by
  rw [both_sum_exact]
  refine (mean_mono ?_).trans (fourth_moment h hn)
  intro u
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  unfold momentWeight
  exact pow_le_pow_right₀ hq (by omega)

end Bernoulli
