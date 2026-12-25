module

public import Bernoulli.RealDefect
import Mathlib.Tactic.Ring

/-!
# Enlarging a lattice by one prime factor

If a matrix of generators loses column rank modulo a prime, adjoin
an integral vector equal to a linear combination divided by that prime.
A single column replacement suffices.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [Fact q.Prime]

theorem det_replace_one (j : κ) (c : κ → ℤ) :
    ((1 : Matrix κ κ ℤ).updateCol j c).det = c j := by
  have he : (fun k => ∑ i, c i • (1 : Matrix κ κ ℤ) k i) = c := by
    funext k
    simp [Matrix.one_apply]
  have h := det_updateCol_sum (1 : Matrix κ κ ℤ) j c
  rw [he,det_one,smul_eq_mul,mul_one] at h
  exact h

theorem unchanged_mul (P : Matrix ι κ ℤ) (j : κ) (w : ι → ℤ) {v : κ → ℤ}
    (h : v j = 0) : (P.updateCol j w) *ᵥ v = P *ᵥ v := by
  funext i
  apply sum_congr rfl
  intro k _
  change P.updateCol j w i k * v k = P i k * v k
  by_cases he : k = j
  · rw [he,h,mul_zero,mul_zero]
  · rw [updateCol_ne he]

theorem mul_unit_col (P : Matrix ι κ ℤ) (j : κ) :
    P *ᵥ Pi.single j (1:ℤ) = P.col j := by
  rw [mulVec_single]
  exact one_smul _ _

theorem enlarge_column (P : Matrix ι κ ℤ) (j : κ) (v : κ → ℤ) (hj : v j = 1)
    (w : ι → ℤ) (a : ℤ) (hw : P *ᵥ v = a • w) :
    ∃ (P' : Matrix ι κ ℤ) (C : Matrix κ κ ℤ), P = P' * C ∧ C.det = a := by
  let e : κ → ℤ := Pi.single j 1
  let c := a • e - (v-e)
  let P' := P.updateCol j w
  have hc : c j = a := by simp [c,e,hj]
  have h0 : (v-e) j = 0 := by simp [e,hj]
  have he : P' *ᵥ c = P.col j := by
    unfold c P' e
    rw [mulVec_sub,mulVec_smul,mul_unit_col,unchanged_mul _ _ _ h0,mulVec_sub,
      mul_unit_col,hw]
    have he' : (P.updateCol j w).col j = w := funext fun _ => updateCol_self
    rw [he',sub_sub_cancel]
  refine ⟨P',(1 : Matrix κ κ ℤ).updateCol j c,?_,(det_replace_one j c).trans hc⟩
  rw [mul_updateCol,Matrix.mul_one,he]
  ext i k
  by_cases h : k = j
  · rw [h,updateCol_self]; rfl
  · rw [updateCol_ne h]
    exact (updateCol_ne h).symm

omit [DecidableEq κ] in
theorem lift_mod_relation (P : Matrix ι κ ℤ) {v : κ → ZMod q}
    (hv : (P.map (Int.castRingHom (ZMod q))) *ᵥ v = 0) (j : κ) (hj : v j = 1) :
    ∃ (x : κ → ℤ) (w : ι → ℤ), x j = 1 ∧ P *ᵥ x = (q:ℤ) • w := by
  let x : κ → ℤ := fun i => ((v i).val : ℤ)
  let f := Int.castRingHom (ZMod q)
  have he : f ∘ x = v := by funext i; simp [f,x]
  have hdiv (i : ι) : (q:ℤ) ∣ (P *ᵥ x) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    change f ((P *ᵥ x) i) = 0
    rw [RingHom.map_mulVec,he]
    exact congrFun hv i
  choose w hw using hdiv
  exact ⟨x,w,by unfold x; rw [hj,ZMod.val_one,Int.natCast_one],funext hw⟩

theorem enlarge_of_drop (P : Matrix ι κ ℤ)
    (h : ¬Function.Injective (P.map (Int.castRingHom (ZMod q))).mulVec) :
    ∃ (P' : Matrix ι κ ℤ) (C : Matrix κ κ ℤ), P = P' * C ∧ C.det = (q:ℤ) := by
  let D := P.map (Int.castRingHom (ZMod q))
  obtain ⟨v,hv,he⟩ : ∃ v ≠ (0 : κ → ZMod q), D *ᵥ v = 0 := by
    by_contra! he
    apply h
    intro u v h
    exact sub_eq_zero.mp (by by_contra e; exact he _ e (by rw [mulVec_sub,h,sub_self]))
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! e
    exact hv (funext e)
  let u := (v j)⁻¹ • v
  have hu : D *ᵥ u = 0 := by unfold u; rw [mulVec_smul,he,smul_zero]
  have huj : u j = 1 := inv_mul_cancel₀ hj
  obtain ⟨x,w,hx,hw⟩ := lift_mod_relation P hu j huj
  exact enlarge_column P j x hx w _ hw

end Bernoulli
