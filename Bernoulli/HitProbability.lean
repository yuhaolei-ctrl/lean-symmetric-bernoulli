module

public import Bernoulli.Hit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A dimension-two bound for a random new column

If the old kernel has dimension at least two, two coordinates can be
recovered successively from the orthogonality conditions. Thus at most
one quarter of all new rows miss the kernel.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Module Finset

variable {ι : Type} [Fintype ι] {B : Sample ι}

theorem exists_two_pivots (h : 2 ≤ corank B) :
    ∃ (i j : ι) (v w : ι → ℝ), i ≠ j ∧ v ∈ nullSpace B ∧ w ∈ nullSpace B ∧
      v i ≠ 0 ∧ w i = 0 ∧ w j ≠ 0 := by
  have hp : 0 < finrank ℝ (nullSpace B) := lt_of_lt_of_le (by decide : 0 < 2) h
  obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp hp
  obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ 0 := by
    by_contra! he
    exact hv (Subtype.ext (funext he))
  let e : nullSpace B →ₗ[ℝ] ℝ :=
    { toFun := fun w => w.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr := e.finrank_range_add_finrank_ker
  have hl := (LinearMap.range e).finrank_le
  rw [finrank_self] at hl
  have hk : 0 < finrank ℝ (LinearMap.ker e) := by unfold corank at h; omega
  obtain ⟨w,hw⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker e)).mp hk
  have hwi : w.val.val i = 0 := w.property
  obtain ⟨j,hj⟩ : ∃ j, w.val.val j ≠ 0 := by
    by_contra! he
    exact hw (Subtype.ext (Subtype.ext (funext he)))
  exact ⟨i,j,v.val,w.val.val,fun he => hj (he ▸ hwi),v.property,w.val.property,hi,hwi,hj⟩

theorem dot_forces_bit {v : ι → ℝ} {x y : ι → Bool} {i : ι}
    (hv : v i ≠ 0) (hx : colVec x ⬝ᵥ v = 0) (hy : colVec y ⬝ᵥ v = 0)
    (he : ∀ k, k ≠ i → v k ≠ 0 → x k = y k) : x i = y i := by
  classical
  unfold dotProduct at hx hy
  rw [← add_sum_erase _ _ (mem_univ i)] at hx hy
  have hs : ∑ k ∈ univ.erase i, colVec x k * v k =
      ∑ k ∈ univ.erase i, colVec y k * v k := by
    refine sum_congr rfl fun k hk => ?_
    by_cases hvk : v k = 0
    · simp [hvk]
    · rw [colVec, colVec, he k (mem_erase.mp hk).1 hvk]
  rw [hs] at hx
  exact bit_injective (mul_right_cancel₀ hv (add_right_cancel (hx.trans hy.symm)))

/-- The two overwritten bits are a free two-bit message. The original row
can be recovered from the remaining coordinates if it misses the kernel. -/
theorem missed_rows_card (h : 2 ≤ corank B) :
    Nat.card {u // ¬Hit B u} * 4 ≤ Nat.card (Unit ⊕ ι → Bool) := by
  classical
  obtain ⟨i,j,v,w,hij,hv,hw,hi,hwi,hj⟩ := exists_two_pivots h
  let X := {u // ¬Hit B u}
  let f : X × (Bool × Bool) → (Unit ⊕ ι → Bool) :=
    fun x a => if a = inr i then x.2.1 else if a = inr j then x.2.2 else x.1.val a
  have orth (x : X) (z : ι → ℝ) (hz : z ∈ nullSpace B) :
      colVec (cross x.val) ⬝ᵥ z = 0 := by
    by_contra e
    exact x.property ⟨z,hz,e⟩
  have inj : Function.Injective f := by
    rintro ⟨x,a,b⟩ ⟨y,c,d⟩ he
    have ha : a = c := by simpa [f] using congrFun he (inr i)
    have hb : b = d := by simpa [f,hij.symm] using congrFun he (inr j)
    have h0 : x.val (inl ()) = y.val (inl ()) := by simpa [f] using congrFun he (inl ())
    have hout (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : cross x.val k = cross y.val k := by
      simpa [f,cross,hki,hkj] using congrFun he (inr k)
    have hj' : cross x.val j = cross y.val j := by
      apply dot_forces_bit hj (orth x w hw) (orth y w hw)
      intro k hkj hk
      exact hout k (by rintro rfl; contradiction) hkj
    have hi' : cross x.val i = cross y.val i := by
      apply dot_forces_bit hi (orth x v hv) (orth y v hv)
      intro k hki _
      by_cases hkj : k = j
      · subst k
        exact hj'
      exact hout k hki hkj
    have hxy : x = y := by
      apply Subtype.ext
      funext k
      rcases k with ⟨⟨⟩⟩|k
      · exact h0
      · by_cases hki : k = i
        · subst k
          exact hi'
        by_cases hkj : k = j
        · subst k
          exact hj'
        exact hout k hki hkj
    rw [hxy,ha,hb]
  have hn := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_prod] at hn
  simpa [X] using hn

theorem prob_hit (h : 2 ≤ corank B) : 3/4 ≤ prob (Hit B) := by
  have hm : prob (fun u => ¬Hit B u) ≤ 1/4 := by
    have hc : 0 < (Nat.card (Unit ⊕ ι → Bool) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [prob, div_le_iff₀ hc]
    have he : (Nat.card {u // ¬Hit B u} : ℝ) * 4 ≤ Nat.card (Unit ⊕ ι → Bool) := by
      exact_mod_cast missed_rows_card h
    linarith
  have he := prob_split (fun _ => True) (Hit B)
  have hall : prob (fun _ : Unit ⊕ ι → Bool => True) = 1 := by
    classical
    rw [prob_eq_mean]
    simp only [ind_of_true trivial, mean_const]
  rw [hall] at he
  simp only [true_and] at he
  linarith

end Bernoulli
