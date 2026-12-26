module

public import Bernoulli.GridCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting all possible extensions without multiple choices of basis
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Sum

variable {L : Parity.Grid (Unit ⊕ I)}

variable {E : Mat (Unit ⊕ I)} {a x : I → ℤ} {d : ℤ}

theorem mem_lifts [NeZero t] (C : Chart A h) {a : I → ZMod t}
    (ha : C.Pass t (rep a) x d) : grid (triangle C.R (rep a) t) ∈ lifts C t x d := by
  classical
  simp only [lifts,dite_eq_right (NeZero.ne t)]
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem lifts_le [NeZero t] (C : Chart A h) :
    ((lifts C t x d).card : ℝ) ≤ C.ways t x d := by
  classical
  simp only [lifts,dite_eq_right (NeZero.ne t)]
  refine (Nat.cast_le.mpr card_image_le).trans_eq ?_
  rw [Chart.ways,sum_ind,Nat.card_eq_fintype_card,Fintype.card_subtype]

open scoped Classical in
noncomputable def extensions (A : Mat I) (h t : ℕ) (x : I → ℤ) (d : ℤ) :=
  univ.biUnion (fun G : Family A h => lifts G.property.chart t x d)

set_option maxHeartbeats 460000 in
theorem count_rec (A : Mat I) (x : I → ℤ) (d : ℤ) (m : ℕ) :
    count (augment A x d) m ≤
      ∑ e ∈ m.divisorsAntidiagonal, layers A e.1 e.2 x d := by
  classical
  let s := m.divisorsAntidiagonal.biUnion (fun e => extensions A e.1 e.2 x d)
  have hh (G : Family (augment A x d) m) : G.val ∈ s := by
    let P : Family A (Index (drop G.val)) := ⟨drop G.val,G.property.lower.1⟩
    let : NeZero (step G.val) := ⟨G.property.full.step.ne'⟩
    obtain ⟨a,ha,hg⟩ := G.property.recover P.property.chart P.property.eq_grid
    refine mem_biUnion.mpr ⟨(Index (drop G.val),step G.val),
      Nat.mem_divisorsAntidiagonal.mpr ⟨G.property.lower.2,G.property.pos.ne'⟩,
      mem_biUnion.mpr ⟨P,mem_univ _,?_⟩⟩
    have he := mem_lifts P.property.chart ha
    rw [hg] at he
    exact he
  have hi : Function.Injective (fun G => (⟨G.val,hh G⟩ : s)) :=
    fun _ _ e => Subtype.ext (congrArg (fun z : s => z.val) e)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hc
  simp only [layers,← Nat.cast_sum]
  exact Nat.cast_le.mpr (hc.trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_biUnion_le)))

end Bernoulli.Frame
