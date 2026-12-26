module

public import Bernoulli.ArcRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstruction from quantized equations and nonpivot labels
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

open Matrix

variable {U : Parity.Grid (Fin n)}

abbrev Label (n l : ℕ) := Fin n → Fin (resolution l)

noncomputable def reportsAt (U : Parity.Grid (Fin n)) (c : Label n l) (i : Fin (tested n)) :=
  linVal (rows U i) c

noncomputable def projected (U : Parity.Grid (Fin n)) (e : Fin (tested n) ↪ Fin n)
    (c : Label n l) (i : Fin (tested n)) : ℤ :=
  ∑ j, rows U i (e j) * ((c (e j)).val:ℤ)

theorem label_pivots (hf : Frame U (rows U)) (l : ℕ) :
    ∃ S : Finset (Fin n), #S = n - tested n ∧ ∀ c d : Label n l,
      (∀ j ∈ S, c j = d j) → reportsAt U c = reportsAt U d → c = d := by
  let M : Matrix (Fin n) (Fin (tested n)) ℝ :=
    Matrix.of fun j i => (rows U i j:ℝ)
  have hm : Function.Injective M.mulVec := Matrix.mulVec_injective_iff.mpr hf.2.2
  obtain ⟨e,he⟩ := Bernoulli.full_minor hm
  let E := univ.map e
  refine ⟨Eᶜ,by simp [E,card_compl],?_⟩
  intro c d hcd hr
  have hp (i) : projected U e c i = projected U e d i := by
    have h := congrFun hr i
    simp only [reportsAt,linVal,← sum_add_sum_compl E] at h
    have hf' : ∑ j ∈ Eᶜ, rows U i j * ((c j).val:ℤ) =
        ∑ j ∈ Eᶜ, rows U i j * ((d j).val:ℤ) := by
      exact sum_congr rfl fun j hj => by rw [hcd _ hj]
    rw [hf'] at h
    simpa only [E,sum_map,projected] using add_right_cancel h
  let a := fun (f : Label n l) j => ((f (e j)).val:ℝ)
  have hv : a c ᵥ* M.submatrix e id = a d ᵥ* M.submatrix e id := by
    ext i
    have ht := congrArg (Int.cast (R := ℝ)) (hp i)
    simp only [projected,Int.cast_sum,Int.cast_mul,Int.cast_natCast] at ht
    simpa only [a,M,vecMul,dotProduct,submatrix_apply,Matrix.of_apply,id_eq,mul_comm] using ht
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← vecMul_injective_iff_isUnit] at he
  have ha := he hv
  funext j
  by_cases hj : j ∈ E
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact Fin.ext (Nat.cast_injective (R := ℝ) (congrFun ha i))
  exact hcd j (mem_compl.mpr hj)

noncomputable def net (U : Parity.Grid (Fin n)) (l : ℕ) : Finset (Label n l) :=
  univ.filter fun c => ∀ i, reportsAt U c i ∈ reports n l

theorem net_bound (hf : Frame U (rows U)) (l : ℕ) :
    #(net U l) ≤ resolution l ^ (n-tested n) * #(reports n l) ^ (tested n) := by
  obtain ⟨S,hs,he⟩ := label_pivots hf l
  let T := (univ : Finset (S → Fin (resolution l))) ×ˢ
    Fintype.piFinset (fun _ : Fin (tested n) => reports n l)
  have ht : #T = resolution l ^ (n-tested n) * #(reports n l) ^ (tested n) := by
    simp [T,Fintype.card_piFinset,hs]
  rw [← ht]
  refine card_le_card_of_injOn (fun c => ((fun j : S => c j), reportsAt U c)) ?_ ?_
  · exact fun c hc => mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (mem_filter.mp hc).2⟩
  intro c _ d _ h
  exact he c d (fun j hj => congrFun (congrArg Prod.fst h) ⟨j,hj⟩) (congrArg Prod.snd h)

end Bernoulli.Cube
