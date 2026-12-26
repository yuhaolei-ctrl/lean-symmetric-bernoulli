module

public import Bernoulli.FreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting a signed expression and its error to the integer lattice
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}
variable {p : ℤ} {S : Finset (Fin n)}

def axes (S : Finset (Fin n)) := span ℤ (Set.range (fun j : S => axis j.val))

theorem axes_rank (S : Finset (Fin n)) : finrank ℤ (axes S) ≤ #S := by
  exact (finrank_range_le_card (R := ℤ) (fun j : S => axis j.val)).trans_eq (Fintype.card_coe _)

theorem axes_mem {a : Finset (Fin n)} (h : a ⊆ S) :
    (∑ j ∈ a, axis j) ∈ axes S := by
  apply Submodule.sum_mem
  intro j hj
  exact subset_span ⟨⟨j,h hj⟩,rfl⟩

omit [NeZero q] in
theorem pairing_axis (v : Fin n → ZMod q) (i : Fin n) : pairing v (axis i) = v i := by
  rw [pairing_eq]
  have he : Profile.reduceVec q (axis i) = Pi.single i (1:ZMod q) := by
    funext j
    by_cases hi : j = i <;> simp [Profile.reduceVec,axis,hi]
  rw [he,single_dotProduct,one_mul]

theorem axis_bits (a : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ a, axis j) i = if i ∈ a then 1 else 0 := by
  rw [Finset.sum_apply]
  simp [axis,Pi.single_apply]

omit [NeZero q] in
theorem lifted {i : Fin n} (hp : |p| ≤ (Freq l:ℤ)) (h : Expressed v U l p S i) :
    ∃ y ∈ U ⊔ axes S, (∀ j, |y j| ≤ (limit n l:ℤ)) ∧ pairing v y = p • v i := by
  obtain ⟨a,ha,b,hb,x,hx,he⟩ := h
  let z := (∑ j ∈ a, axis j) - ∑ j ∈ b, axis j
  refine ⟨p • z + x,Submodule.add_mem _
    ((show axes S ≤ U ⊔ axes S from le_sup_right) ((axes S).smul_mem _ ((axes S).sub_mem (axes_mem ha) (axes_mem hb))))
    ((show U ≤ U ⊔ axes S from le_sup_left) hx.1),?_,?_⟩
  · intro j
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,limit,Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hx.2 j))
    have hz : |z j| ≤ 1 := by
      unfold z
      rw [Pi.sub_apply,axis_bits,axis_bits]
      split <;> split <;> norm_num
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hp
  · unfold z
    simp only [map_add,map_smul,map_sub,map_sum,pairing_axis]
    exact he.symm

variable {A : Sample (Fin n)}

theorem representation_cost (w : Scale n l u) (hA : ¬ BitSingular A)
    (hv : v ∈ Profile.nullGroup q A) (hp : |p| ≤ (Freq l:ℤ))
    (h : ∀ i, Expressed v U l p S i) (hs : Separated U)
    (hk : V ≤ (pairing v).ker) :
    2*log (addOrderOf (p • v)) ≤ logSq (U ⊓ V) +
      ((finrank ℤ U:ℝ) - finrank ℤ (U ⊓ V : Parity.Grid (Fin n)) + #S) * (10^17 * l) := by
  choose η hη hb he using fun i => lifted hp (h i)
  have hc (i) := w.norm_cost (combine_box (A := A) hb i)
  have hh := order_height (by positivity : (0:ℝ) ≤ 10^17*l) hA
    ((Profile.nullGroup q A).zsmul_mem hv p) he hη hc
    (inf_le_right.trans hk : U ⊓ V ≤ _) (inf_le_left.trans le_sup_left)
  have hr := (volume_submod hs (axes S)).1
  have ht : finrank ℤ (U ⊔ axes S : Parity.Grid (Fin n)) ≤ finrank ℤ U + #S := by
    have := axes_rank S
    omega
  have hz := Nat.cast_le (α := ℝ) |>.mpr ht
  rw [Nat.cast_add] at hz
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [hz]) (by positivity)))

end Bernoulli.Cube
