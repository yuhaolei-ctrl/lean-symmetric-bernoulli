module

public import Bernoulli.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Which coordinates can be deleted?

In corank one the invertible principal deletions are precisely the nonzero
coordinates of any generator of the kernel. The other coordinates, divided
by the negative of the pivot, are the coefficients of the new column.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Module

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : Sample ι}
  {u : Unit ⊕ ι → Bool} {z : Unit ⊕ ι → ℝ}

theorem kernel_multiple {v w : ι → ℝ} (hc : corank B = 1)
    (hv : v ∈ nullSpace B) (hne : v ≠ 0) (hw : w ∈ nullSpace B) :
    ∃ c : ℝ, c • v = w := by
  let a : nullSpace B := ⟨v,hv⟩
  have ha : a ≠ 0 := fun e => hne (congrArg (fun y : nullSpace B => y.val) e)
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hc ⟨w,hw⟩
  exact ⟨c,congrArg (fun y : nullSpace B => y.val) h⟩

theorem mem_null_relabel (e : κ ≃ ι) {v : ι → ℝ} (hv : v ∈ nullSpace B) :
    v ∘ e ∈ nullSpace (relabel e B) := by
  rw [mem_nullSpace]
  funext i
  change (∑ k : κ, bits B (e i) (e k) * v (e k)) = 0
  rw [Equiv.sum_comp e (fun j => bits B (e i) j * v j)]
  exact congrFun (mem_nullSpace.mp hv) (e i)

omit [Fintype ι] [Fintype κ] in
theorem comp_ne_zero (e : κ ≃ ι) {v : ι → ℝ} (hne : v ≠ 0) : v ∘ e ≠ 0 := by
  intro h
  apply hne
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun h j

variable [DecidableEq ι]

theorem invertible_core (hc : corank (border B u) = 1)
    (hz : z ∈ nullSpace (border B u)) (hne : z (inl ()) ≠ 0) : ¬BitSingular B := by
  intro hs
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  have hp : pad v ∈ nullSpace (border B u) := by
    apply pad_mem.mpr
    refine ⟨hv0,?_⟩
    by_contra h
    exact hne (Hit.head_zero (B := B) (u := u) ⟨v,hv0,h⟩ hz)
  have hnz : z ≠ 0 := by intro he; apply hne; rw [he]; rfl
  obtain ⟨c,he⟩ := kernel_multiple hc hz hnz hp
  have he0 := congrFun he (inl ())
  rw [Pi.smul_apply, smul_eq_mul, pad_head] at he0
  have hz0 := (mul_eq_zero.mp he0).resolve_right hne
  rw [hz0,zero_smul] at he
  exact hv (funext fun i => (congrFun he (inr i)).symm)

theorem solveCol_tail (hB : ¬BitSingular B) (hz : z ∈ nullSpace (border B u)) :
    tailVec z = (-z (inl ())) • solveCol B (cross u) := by
  have ht := tail_mul B u z
  rw [mem_nullSpace.mp hz] at ht
  change (0 : ι → ℝ) = _ at ht
  have he : bits B *ᵥ tailVec z = - (z (inl ()) • colVec (cross u)) :=
    eq_neg_of_add_eq_zero_right ht.symm
  calc
    _ = (bits B)⁻¹ *ᵥ bits B *ᵥ tailVec z := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), one_mulVec]
    _ = _ := by rw [he, mulVec_neg, mulVec_smul, neg_smul, solveCol]

theorem head_nonzero (hB : ¬BitSingular B) (hz : z ∈ nullSpace (border B u))
    (hnz : z ≠ 0) : z (inl ()) ≠ 0 := by
  intro he
  have ht := solveCol_tail hB hz
  rw [he,neg_zero,zero_smul] at ht
  apply hnz
  funext i
  rcases i with ⟨⟨⟩⟩|i
  · exact he
  · exact congrFun ht i

theorem corank_border_le (hB : ¬BitSingular B) (u : Unit ⊕ ι → Bool) :
    corank (border B u) ≤ 1 := by
  let f : nullSpace (border B u) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.val (inl ())
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b he
    change a.val (inl ()) = b.val (inl ()) at he
    have ht := solveCol_tail hB a.property
    rw [he, ← solveCol_tail hB b.property] at ht
    apply Subtype.ext
    funext k
    rcases k with ⟨⟨⟩⟩|k
    · exact he
    · exact congrFun ht k
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq (finrank_self ℝ)

theorem fitsFresh_iff (B : Sample ι) (u : Unit ⊕ ι → Bool) :
    Fits Fresh B u ↔ Exceptional (border B u) ∧ ¬BitSingular B := by
  constructor
  · rintro ⟨hB,hx,h⟩
    exact ⟨⟨h,fun ht => trivial_or_fresh hB ht hx⟩,hB⟩
  · rintro ⟨h,hB⟩
    exact ⟨hB,((exceptional_border hB).mp h).2,h.1⟩

theorem fitsFreshFirst_iff (A : Sample (Unit ⊕ ι)) :
    FitsFirst Fresh A ↔ Exceptional A ∧ ¬BitSingular (core A) := by
  rw [FitsFirst, fitsFresh_iff, headRow, border_core]

theorem core_invertible_iff {A : Sample (Unit ⊕ ι)} (hc : corank A = 1)
    (hz : z ∈ nullSpace A) (hne : z ≠ 0) : ¬BitSingular (core A) ↔ z (inl ()) ≠ 0 := by
  have h : border (core A) (headRow A) = A := border_core A
  have hz' : z ∈ nullSpace (border (core A) (headRow A)) := by rw [h]; exact hz
  exact ⟨fun hB => head_nonzero hB hz' hne,
    fun he => invertible_core (by rw [h]; exact hc) hz' he⟩

theorem core_corank_le {A : Sample (Unit ⊕ ι)} (h : ¬BitSingular (core A)) : corank A ≤ 1 := by
  simpa only [border_core] using corank_border_le h (row (inl ()) A)

theorem tail_eq_solve {A : Sample (Unit ⊕ ι)} (h : ¬BitSingular (core A))
    (hz : z ∈ nullSpace A) :
    tailVec z = (-z (inl ())) • solveCol (core A) (cross (headRow A)) := by
  apply solveCol_tail h
  rw [headRow, border_core]
  exact hz

end Bernoulli
