module

public import Bernoulli.TorsionCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the smallest maximizing torsion threshold
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {K U : AddSubgroup G} {d e j : ℕ}
variable [Finite G]

noncomputable def score (K : AddSubgroup G) (j d : ℕ) : ℝ :=
  log (num K d : ℝ) - j * log d

structure Peak (K : AddSubgroup G) (j d : ℕ) : Prop where
  pos : 0 < d
  above : ∀ e, 0 < e → score K j e ≤ score K j d
  first : ∀ e, 0 < e → e < d → score K j e < score K j d

theorem has_exponent (G : Type) [AddCommGroup G] [Finite G] :
    AddMonoid.ExponentExists G :=
  ⟨Nat.card G,Nat.card_pos,fun x => addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (addOrderOf_dvd_natCard x)⟩

theorem smaller_order (K : AddSubgroup G) (_hd : 0 < d) :
    ∃ x : K, addOrderOf x ∣ d ∧ num K (addOrderOf x) = num K d := by
  let U := cut K d
  obtain ⟨z,hz⟩ := AddMonoid.exists_addOrderOf_eq_exponent (has_exponent U)
  let x : K := ⟨z.val,z.property.1⟩
  have hx : addOrderOf x = addOrderOf z := by
    rw [← AddSubgroup.addOrderOf_coe x,← AddSubgroup.addOrderOf_coe z]
  have hm : addOrderOf x ∣ d := by
    rw [← AddSubgroup.addOrderOf_coe x]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr z.property.2
  refine ⟨x,hm,congrArg (fun L : AddSubgroup G => Nat.card L) (le_antisymm (cut_mono K hm) ?_)⟩
  intro y hy
  refine ⟨hy.1,addOrderOf_dvd_iff_nsmul_eq_zero.mp ?_⟩
  rw [hx,hz]
  have he := AddMonoid.addOrder_dvd_exponent (⟨y,hy⟩ : U)
  rwa [← AddSubgroup.addOrderOf_coe] at he

theorem peak_exists (K : AddSubgroup G) (j : ℕ) : ∃ d, Peak K j d := by
  classical
  let := Fintype.ofFinite K
  let P := fun d => 0 < d ∧ ∀ e, 0 < e → score K j e ≤ score K j d
  have he : ∃ d, P d := by
    obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x : K => score K j (addOrderOf x)) univ_nonempty
    refine ⟨_,addOrderOf_pos x,fun e h => ?_⟩
    obtain ⟨y,hd,hy⟩ := smaller_order K h
    refine le_trans ?_ (hx y (mem_univ y))
    change score K j e ≤ score K j (addOrderOf y)
    rw [score,score,hy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (log_le_log
      (Nat.cast_pos.mpr (addOrderOf_pos _)) (Nat.cast_le.mpr (Nat.le_of_dvd h hd)))
      (Nat.cast_nonneg _)) _
  obtain ⟨hp,hm⟩ := Nat.find_spec he
  refine ⟨_,hp,hm,?_⟩
  intro e he' hd
  by_contra! hn
  exact hd.not_ge (Nat.find_min' he (show P e from ⟨he',fun i hi => (hm i hi).trans hn⟩))

noncomputable def pivot (K : AddSubgroup G) (j : ℕ) := (peak_exists K j).choose

theorem pivot_best (K : AddSubgroup G) (j : ℕ) : Peak K j (pivot K j) :=
  (peak_exists K j).choose_spec

noncomputable def W (K : AddSubgroup G) (j : ℕ) := score K j (pivot K j)

theorem Peak.realized (h : Peak K j d) : ∃ x : K, addOrderOf x = d := by
  obtain ⟨x,hx,he⟩ := smaller_order K h.pos
  refine ⟨x,(Nat.le_of_dvd h.pos hx).eq_of_not_lt ?_⟩
  intro ht
  have hh := h.first _ (addOrderOf_pos x) ht
  rw [score,score,he] at hh
  exact hh.not_ge (sub_le_sub_left (mul_le_mul_of_nonneg_left (log_le_log
    (Nat.cast_pos.mpr (addOrderOf_pos _)) (Nat.cast_le.mpr ht.le)) (Nat.cast_nonneg _)) _)

theorem lower (K : AddSubgroup G) (j : ℕ) (hd : 0 < d) :
    score K j d ≤ W K j := (pivot_best _ _).above d hd

theorem W_nonneg (K : AddSubgroup G) (j : ℕ) : 0 ≤ W K j := by
  refine le_trans ?_ (lower K j (by decide : 0 < 1))
  simpa only [score,Nat.cast_one,log_one,mul_zero,sub_zero] using log_natCast_nonneg (num K 1)

theorem pivot_bound (K : AddSubgroup G) (j : ℕ) :
    (j:ℝ)*log (pivot K j) ≤ log (Nat.card K) := by
  exact le_trans (sub_nonneg.mp (W_nonneg K j))
    (log_le_log (Nat.cast_pos.mpr (num_pos _ _)) (Nat.cast_le.mpr (num_le _ _)))

end Bernoulli.Profile
