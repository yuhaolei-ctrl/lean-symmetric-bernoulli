module

public import Bernoulli.RecoverTuple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short description of a plane close to a large character fiber
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

def pairing {I : Type} [Fintype I] (v : I → ZMod q) : (I → ℤ) →ₗ[ℤ] ZMod q where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,mul_smul,smul_eq_mul,RingHom.id_apply,smul_sum]

omit [NeZero q] in
theorem pairing_eq {I : Type} [Fintype I] (v : I → ZMod q) (x : I → ℤ) :
    pairing v x = Profile.reduceVec q x ⬝ᵥ v :=
  sum_congr rfl fun _ _ => zsmul_eq_mul _ _

omit [NeZero q] in
theorem pairing_bits {I : Type} [Fintype I] (v : I → ZMod q) (x : I → Bool) :
    pairing v (intCol x) = walk v univ x := by
  rw [pairing_eq,Profile.reduce_word,word_dot]

structure Cover (u : ℕ) (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) : Prop where
  wide : target n < finrank ℤ U
  approx : ∃ V : Parity.Grid (Fin n), V ≤ (pairing v).ker ∧ Close u U V

omit [NeZero q] in
theorem fiber_plane (w : Scale n l u) {J : Type} [Finite J] [Nonempty J]
    (X : J → Fin n → ℤ) (hi : Function.Injective X)
    (hx : ∀ j i, |X j i| ≤ ((1:ℕ):ℤ)) (hh : ∀ i j, pairing v (X i) = pairing v (X j))
    (hz : (n:ℝ) ≤ 1000*totalLog J) : ∃ s : Seed n u, Cover u v (plane s) := by
  obtain ⟨S,hS,he,hs⟩ := packed_slice X hx (5*u)
  obtain ⟨a,ha⟩ := hS
  let b : S := ⟨a,ha⟩
  let V := lattice X S
  unfold stride at he
  rw [Fintype.card_fin] at he
  have hw := w.window
  have h0 : ((0:ℕ):ℝ)*((2:ℝ)^u)^110 ≤ n := by simp
  have hz' : (n:ℝ) ≤ totalLog J * 2^u := hz.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hw.base]) (totalLog_nonneg J))
  have hr := hw.retained h0 hz' (he.trans (add_le_add (box_log_rank hx hi b) (packing_cost n u)))
  have hp : 0 < finrank ℤ (lattice X S) := by have := hw.rank_linear hr; omega
  have hl := packed_height hx hs hp ((Fintype.card_fin n).le.trans hw.hi.le)
  rw [Fintype.card_fin] at hl
  have hv : logSq V ≤ 250*n*(u:ℝ) := by
    refine (hl.trans (hw.height hr)).trans ?_
    have ht := Nat.cast_le (α := ℝ) |>.mpr ((grid_le V).trans_eq (Fintype.card_fin _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
  have hj : (n:ℝ) ≤ 2000*totalLog S := by
    have hu := hw.loss h0
    have ht : 1000*selectionLoss n 1 0 (5*u) (5*u) ≤ (n:ℝ)/2 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^u by positivity)
      linarith only [hu,mul_le_mul_of_nonneg_left hw.base (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) n]
    change (n:ℝ) ≤ 2000*sizeLog S
    linarith only [hz,he,packing_cost n u,ht]
  let Y := fun j : S => X j - X b
  have hy : Function.Injective Y :=
    fun _ _ h => Subtype.ext (hi (sub_left_inj.mp h))
  have hY (j : S) (i) : |Y j i| ≤ ((2:ℕ):ℤ) := by
    change |X j i - X b i| ≤ _
    have := abs_le.mp (hx j i)
    have := abs_le.mp (hx b i)
    rw [abs_le]
    omega
  have hmem (j : S) : Y j ∈ V := (diffPoint X b j).property
  have : Nonempty S := ⟨b⟩
  obtain ⟨s,hs,hc⟩ := choose_tuple w hy hY hj hv hmem
  refine ⟨s,hs,V,?_,hc⟩
  apply span_le.mpr
  rintro _ ⟨i,_,j,_,rfl⟩
  change pairing v (X i - X j) = 0
  rw [map_sub,hh i j,sub_self]

omit [NeZero q] in
theorem atomic_plane (w : Scale n l u) {a : ZMod q} (h : exp (-0.69*n) < atom (walk v univ) a) :
    ∃ s : Seed n u, Cover u v (plane s) := by
  let J := {x // walk v univ x = a}
  have ht : (Nat.card (Fin n → Bool):ℝ) = 2^n := by simp [Nat.card_eq_fintype_card]
  change _ < (Nat.card J:ℝ) / _ at h
  rw [ht,lt_div_iff₀ (by positivity)] at h
  have hp := lt_trans (by positivity) h
  have : Nonempty J := (Nat.card_pos_iff.mp (Nat.cast_pos.mp hp)).1
  have hz := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at hz
  apply fiber_plane w (fun j : J => intCol j.val) (intCol_inj.comp Subtype.val_injective)
  · intro j i
    unfold intCol
    split <;> norm_num
  · intro i j
    rw [pairing_bits,pairing_bits,i.property,j.property]
  · rw [totalLog]
    linarith only [hz,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]

end Bernoulli.Cube
