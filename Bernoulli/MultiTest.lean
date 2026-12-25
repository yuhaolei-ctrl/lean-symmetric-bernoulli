module

public import Bernoulli.PowerMoment
import Mathlib.Tactic.Ring

/-!
# Simultaneous rectangular tests on a common sample

Dualizing the whole tuple preserves the joint distribution of the tests.
This allows moments of the kernel size, with all tuples included.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Finset

variable {ι κ Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] {q : ℕ} [Fact q.Prime]

theorem sum_over_tuples (P : Ω → Prop) :
    ∑ v : κ → Ω, ind (∀ i, P (v i)) = (∑ y, ind (P y))^Fintype.card κ := by
  classical
  rw [← card_univ,← prod_const]
  simp_rw [← ind_all (ι := κ)]
  exact (Fintype.prod_sum (fun (_ : κ) (y : Ω) => ind (P y))).symm

theorem kernel_moment_eq (κ : Type) [Fintype κ] [DecidableEq κ]
    (D : Ω → Matrix ι ι (ZMod q)) :
    mean (fun u => (q:ℝ)^(defect (D u) * Fintype.card κ)) =
      ∑ v : κ → ι → ZMod q, prob (fun u => ∀ i, D u *ᵥ v i = 0) := by
  simp only [prob_eq_mean]
  rw [← mean_sum (fun (v : κ → ι → ZMod q) u => ind (∀ i, D u *ᵥ v i = 0))]
  congr 1
  funext u
  rw [sum_over_tuples (fun y => D u *ᵥ y = 0),kernel_count,pow_mul]
  have := rank_defect (D u)
  rw [show Fintype.card ι - (D u).rank = defect (D u) by omega]

/-- A rectangular block and its transpose, with both diagonal blocks zero. -/
def offBlock (s : ι × ι → ZMod q) : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q) :=
  fromBlocks 0 (of fun i j => s (i,j)) (of fun i j => s (j,i)) 0

omit [DecidableEq ι] in
theorem offBlock_mul (s : ι × ι → ZMod q) (v : ι ⊕ ι → ZMod q) :
    offBlock s *ᵥ v = rectTest (v ∘ inl) (v ∘ inr) s := by
  funext i
  rcases i with i|i <;> simp [mulVec,dotProduct,Fintype.sum_sum_type,offBlock,rectTest]

theorem multi_domination (v : κ → ι ⊕ ι → ZMod q) (T : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q)) :
    prob (fun b : ι × ι → Bool => ∀ i, (offBlock (fieldBit ∘ b) + T) *ᵥ v i = 0) ≤
      prob (fun u : ι × ι → Coin 4 => ∀ i, offBlock (lazyColumn u) *ᵥ v i = 0) := by
  let F := fun (s : ι × ι → ZMod q) (p : κ × (ι ⊕ ι)) => (offBlock s *ᵥ v p.1) p.2
  let G := fun (w : κ × (ι ⊕ ι) → ZMod q) (p : ι × ι) =>
    ∑ i, rectDual (v i ∘ inl) (v i ∘ inr) (fun j => w (i,j)) p
  let a := fun p : κ × (ι ⊕ ι) => -(T *ᵥ v p.1) p.2
  have hp (w s) : w ⬝ᵥ F s = ∑ p, G w p * s p := by
    rw [dotProduct,Fintype.sum_prod_type]
    simp only [G,F,sum_mul,offBlock_mul]
    rw [sum_comm (s := (univ : Finset (ι × ι)))]
    exact sum_congr rfl fun i _ => rect_phase _ _ (fun j => w (i,j)) _
  refine le_trans ?_ ((linear_domination F G hp a).trans ?_)
  · apply prob_mono
    intro b hb
    funext p
    have e := hb p.1
    rw [add_mulVec,add_eq_zero_iff_eq_neg] at e
    exact congrFun e p.2
  · apply prob_mono
    intro u hu i
    funext j
    exact congrFun hu (i,j)

theorem offBlock_kernel (u : ι × ι → Coin 4) :
    ∑ v : ι ⊕ ι → ZMod q, ind (offBlock (lazyColumn u) *ᵥ v = 0) =
      (q:ℝ)^(2*codim (sampledSpan (ZMod q) lazyColumn (Equiv.curry _ _ _ u))) := by
  let D := lazyMatrix q (Equiv.curry _ _ _ u)
  let f := fun p : (ι → ZMod q) × (ι → ZMod q) => ind (D *ᵥ p.2 = 0 ∧ Dᵀ *ᵥ p.1 = 0)
  trans ∑ p, f p
  · apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι ι (ZMod q))
    intro v
    rw [offBlock_mul]
    have hz : (0 : ι ⊕ ι → ZMod q) = Sum.elim (0 : ι → ZMod q) (0 : ι → ZMod q) :=
      by funext z; cases z <;> rfl
    rw [hz,rectTest_eq]
    unfold f
    rw [funext_iff (f := D *ᵥ _),funext_iff (f := Dᵀ *ᵥ _)]
    rfl
  · rw [Fintype.sum_prod_type]
    simp only [f,ind_and,← sum_mul,← mul_sum,kernel_count,rank_transpose,lazy_codim,
      two_mul,pow_add,D]

theorem offBlock_moment (T : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q)) (d : ℕ) :
    mean (fun b : ι × ι → Bool =>
      (q:ℝ)^(defect (offBlock (fieldBit ∘ b) + T) * (2*d))) ≤
      mean (fun u : LazySample ι 4 => powerWeight d (sampledSpan (ZMod q) lazyColumn u)) := by
  let D := fun b => offBlock (fieldBit ∘ b) + T
  let F := fun (v : Fin (2*d) → ι ⊕ ι → ZMod q) (u : ι × ι → Coin 4) =>
    ind (∀ i, offBlock (lazyColumn u) *ᵥ v i = 0)
  have he := kernel_moment_eq (Fin (2*d)) D
  rw [Fintype.card_fin] at he
  refine (he.le.trans (sum_le_sum fun v _ => multi_domination v T)).trans_eq ?_
  simp only [prob_eq_mean]
  rw [← mean_sum F]
  apply mean_equiv (Equiv.curry ι ι (Coin 4))
  intro u
  unfold F
  rw [sum_over_tuples (fun y : ι ⊕ ι → ZMod q => offBlock (lazyColumn u) *ᵥ y = 0),
    offBlock_kernel,Fintype.card_fin,powerWeight,Nat.cast_pow,← pow_mul,← pow_mul]
  congr 1
  ring

end Bernoulli
