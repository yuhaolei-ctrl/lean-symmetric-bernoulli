module

public import Bernoulli.FixedBound
public import Bernoulli.NarrowArc
import Mathlib.Tactic.Positivity

/-!
# Fourier decay for all nonzero solutions of a shifted linear system
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m : ℕ} [Fact q.Prime]

def Peaked {q : ℕ} [NeZero q] (v : ι → ZMod q) : Prop :=
  (1/2:ℝ)^Fintype.card ι ≤ ∏ i, fast (v i) ^ smoothPower

def PeakedSolution (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) (A : Sample ι) : Prop :=
  ∃ v ≠ (0 : ι → ZMod q), Peaked v ∧ (binary (ZMod q) A + T) *ᵥ v = z

theorem peaked_dense_bound (h : FieldRange q m) (hq : 65536 ≤ q) (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) :
    prob (fun A => ∃ v : ι → ZMod q, Fintype.card ι / 128 < #(active v) ∧
      Peaked v ∧ (binary (ZMod q) A + T) *ᵥ v = z) ≤ (1/4:ℝ)^Fintype.card ι := by
  classical
  let V := univ.filter fun v : ι → ZMod q => Fintype.card ι / 128 < #(active v) ∧ Peaked v
  let P := fun v => Equations v (z - T *ᵥ v)
  refine le_trans ?_ ((prob_union_le_sum V P).trans (controlled_atom_sum h hn V (fun v => z - T *ᵥ v)
    (controlled_product (fun x => fast x ^ smoothPower)
      (fun x => pow_nonneg (fast_range x).1 _) (fun x => pow_le_one₀ (fast_range x).1 (fast_range x).2)
      (fast_smooth hq) V (fun _ hv => (mem_filter.mp hv).2.2)) ?_))
  · apply prob_mono
    rintro A ⟨v,ha,hr,he⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,ha,hr⟩,affine_iff.mp he⟩
  intro v hv S hS
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt hS (mem_filter.mp hv).2.1)
  exact ⟨i,hne,mem_active.mp hi⟩

theorem peaked_solution_bound (h : FieldRange q m) (hq : 65536 ≤ q) (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) :
    prob (PeakedSolution T z) ≤ (3/5:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι := by
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (affine_sparse_all T z) (peaked_dense_bound h hq hn T z)))
  apply prob_mono
  rintro A ⟨v,hv,hr,he⟩
  rcases le_or_gt #(active v) (Fintype.card ι / 128) with ha|ha
  · exact Or.inl ⟨v,he,active_pos hv,ha⟩
  · exact Or.inr ⟨v,ha,hr,he⟩

/-- A large Fourier coefficient at some nonzero frequency. -/
def Resonant {q : ℕ} [NeZero q] (v : ι → ZMod q) : Prop := ∃ r : ZMod q, r ≠ 0 ∧ Peaked (r • v)

def ResonantSolution {q : ℕ} [NeZero q] (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) (A : Sample ι) : Prop :=
  ∃ v ≠ (0 : ι → ZMod q), Resonant v ∧ (binary (ZMod q) A + T) *ᵥ v = z

theorem resonant_solution_bound (h : FieldRange q m) (hq : 65536 ≤ q)
    (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (T : Matrix ι ι (ZMod q)) (z : ι → ZMod q) :
    prob (ResonantSolution T z) ≤ (q:ℝ) * ((3/5:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι) := by
  refine le_trans ?_ ((prob_union_le_sum univ (fun r : ZMod q => PeakedSolution T (r • z))).trans ?_)
  · apply prob_mono
    rintro A ⟨v,hv,⟨r,hr,hp⟩,he⟩
    exact ⟨r,mem_univ _,r • v,smul_ne_zero hr hv,hp,by rw [mulVec_smul,he]⟩
  refine (sum_le_sum fun r _ => peaked_solution_bound h hq hn T (r • z)).trans_eq ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

end Bernoulli
