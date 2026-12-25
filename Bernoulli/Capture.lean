module

public import Bernoulli.GridWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering a subspace from a tuple of small vectors

Minimize the height with a rank price a. Submodularity shows that
few new dimensions can lie outside the isotropic lattice. A second
price b bounds the cost of encoding the tuple.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I : Type} [Fintype I] {T U L : Grid I} {H a b d t : ℕ}

theorem intersection_large (ha : 0 < a) (hp : 0 < Real.log a)
    (h : Cheapest T a U) (hl : T ≤ L) (hh : 8 * logSq L ≤ (t:ℝ) * Real.log a)
    (ht : t ≤ finrank ℤ U) :
    7 * finrank ℤ U ≤ 8 * finrank ℤ (U ⊓ L : Grid I) := by
  have hm := h.le_charge ha (le_inf h.1 hl)
  have hs := log_submod h.2.1 L
  have h0 := logSq_nonneg (U ⊔ L)
  have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) hp.le
  unfold charge at hm
  have he : (7:ℝ) * finrank ℤ U ≤ 8 * finrank ℤ (U ⊓ L : Grid I) :=
    le_of_mul_le_mul_right (by linarith only [hm,hs,h0,ht',hh]) hp
  exact_mod_cast he

theorem cheap_capture (ha : 0 < a) (hp : 0 < Real.log a) (hb : 0 ≤ Real.log b)
    (h : Cheapest T a U) (hl : T ≤ L) (hh : charge a L ≤ (t:ℝ) * Real.log b)
    (ht : t ≤ finrank ℤ U) :
    charge b U ≤ 2 * finrank ℤ U * Real.log b := by
  have hm := h.le_charge ha hl
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℤ U)) hp.le
  have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) hb
  unfold charge at *
  linarith only [hm,hc,hh,ht']

noncomputable def recover (a : ℕ) (x : Fin t → I → ℤ) :=
  minimum (span ℤ (Set.range x)) a

def Captured [DecidableEq I] (a b H t d : ℕ) (A : Sample I) : Prop :=
  ∃ x : Fin t → I → ℤ, (∀ j i, |x j i| ≤ (H:ℤ)) ∧
    finrank ℤ (recover a x) = d ∧
    charge b (recover a x) ≤ 2 * (d:ℝ) * Real.log b ∧
    d/2 ≤ defect (normalForm (recover a x) (bits A))

def Nearly (Q : Matrix I I ℝ) (L : Grid I) (t : ℕ) : Prop :=
  ∃ V ≤ L, Isotropic Q V ∧ 8 * (finrank ℤ L - finrank ℤ V) ≤ t

theorem Isotropic.nearly {Q : Matrix I I ℝ} (h : Isotropic Q L) (t : ℕ) :
    Nearly Q L t := ⟨L,le_rfl,h,by omega⟩

theorem capture [DecidableEq I] {A : Sample I} (hA : ¬BitSingular A)
    (ha : 0 < a) (hp : 0 < Real.log a) (hb : 0 ≤ Real.log b)
    (hl : Nearly (bits A)⁻¹ L t) (hg : Generated L H) (ht : t ≤ finrank ℤ L)
    (hh : 8 * logSq L ≤ (t:ℝ) * Real.log a) (hc : charge a L ≤ (t:ℝ) * Real.log b) :
    ∃ d, t ≤ d ∧ 3*d ≤ 2 * Fintype.card I ∧ Captured a b H t d A := by
  obtain ⟨x,hx,hy,hi⟩ := tuple_exists hg ht
  let U := recover a x
  have hm : Cheapest (span ℤ (Set.range x)) a U := minimum_spec _ ha
  have hs : span ℤ (Set.range x) ≤ L := span_le.mpr (Set.range_subset_iff.mpr hx)
  have ht' : t ≤ finrank ℤ U := tuple_rank (fun j => hm.1 (subset_span ⟨j,rfl⟩)) hi
  have hv := intersection_large ha hp hm hs hh ht'
  obtain ⟨V,hV,hi',hd'⟩ := hl
  have hq : Isotropic (bits A)⁻¹ (U ⊓ V) := fun v h w g => hi' v h.2 w g.2
  have h1 := (volume_submod hm.2.1 V).1
  have h2 := (volume_submod hm.2.1 L).1
  have h3 : finrank ℤ (U ⊔ V : Grid I) ≤ finrank ℤ (U ⊔ L : Grid I) :=
    Submodule.finrank_mono (sup_le_sup_left hV U)
  have hd := normal_drop hA hq (show U ⊓ V ≤ U from inf_le_left)
  have hr := rank_defect (normalForm U (bits A))
  rw [Fintype.card_fin] at hr
  have := normal_rank U
  refine ⟨finrank ℤ U,ht',by omega,x,hy,rfl,cheap_capture ha hp hb hm hs hc ht',?_⟩
  change finrank ℤ U / 2 ≤ defect (normalForm U (bits A))
  omega

end Bernoulli.Parity
