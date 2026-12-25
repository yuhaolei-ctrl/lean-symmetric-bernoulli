module

public import Bernoulli.CarryCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many trajectories with the same sequence of affine corrections
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

theorem cost_nonneg (v : I → ZMod q) : 0 ≤ cost v :=
  sum_nonneg (fun _ _ => loss_nonneg _)

theorem cost_add (v z : I → ZMod q) : cost (v+z) ≤ 2*cost v + 2*cost z := by
  simp only [cost,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => char_add_bound _ _

theorem cost_sub (v z : I → ZMod q) : cost (v-z) ≤ 2*cost v + 2*cost z := by
  rw [sub_eq_add_neg]
  have he : cost (-z) = cost z := by simp [cost,loss,char_neg_conj]
  exact (cost_add _ _).trans_eq (by rw [he])

noncomputable def band (V : AddSubgroup (I → ZMod q)) (R : ℝ) : Finset (I → ZMod q) := by
  classical
  exact univ.filter (fun x => x ∈ V ∧ cost x ≤ R)

@[simp] theorem mem_band {V : AddSubgroup (I → ZMod q)} {R : ℝ} {x : I → ZMod q} :
    x ∈ band V R ↔ x ∈ V ∧ cost x ≤ R := by classical simp [band]

theorem twice_sub {V : AddSubgroup (I → ZMod q)} {R : ℝ}
    (x y : band V R) : x.val + x.val - y.val ∈ band V (10*R) := by
  obtain ⟨hx,h⟩ := mem_band.mp x.property
  obtain ⟨hy,h'⟩ := mem_band.mp y.property
  exact mem_band.mpr ⟨V.sub_mem (V.add_mem hx hx) hy,by
    linarith only [h,h',cost_sub (x.val+x.val) y.val,cost_add x.val x.val]⟩

variable {V : AddSubgroup (I → ZMod q)} {R : ℝ} {m : ℕ}

noncomputable def chain (x : Fin (m+1) → band V R) : Fin m → band V (10*R) :=
  fun i => ⟨_,twice_sub (x i.castSucc) (x i.succ)⟩

theorem chain_diff {x y : Fin (m+1) → band V R} (h : chain x = chain y)
    (i : Fin (m+1)) :
    (x i).val - (y i).val = (2^i.val:ℕ) • ((x 0).val - (y 0).val) := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have he := congrArg Subtype.val (congrFun h j)
    simp only [chain] at he
    rw [Fin.val_succ,pow_succ',mul_smul,← show (x j.castSucc).val - (y j.castSucc).val =
      (2^j.val:ℕ) • ((x 0).val - (y 0).val) from ih,two_smul]
    exact sub_eq_iff_eq_add.mpr (by
      have ht := sub_eq_sub_iff_sub_eq_sub.mp he
      rw [← sub_add_sub_comm] at ht
      exact (sub_eq_iff_eq_add.mp ht.symm))

theorem band_chain [DecidableEq I] {B : Sample I} (hm : Fintype.card I < 2^m)
    (hB : ¬BitSingular B) {w : ℝ} (hw : 0 ≤ w)
    (hb : ∀ x ∈ V, binary (ZMod q) B *ᵥ x = 0) :
    (#(band V R):ℝ)^(m+1) ≤ (#(band V (10*R)):ℝ)^m *
      Real.exp ((m:ℝ) * (2*Fintype.card I * Real.exp (-w) + w*(4*R))) := by
  classical
  let X := Fin (m+1) → band V R
  let Y := Fin m → band V (10*R)
  let T := (univ : Finset (I → ZMod q)).filter
    (fun z => z ∈ V ∧ ∀ j : Fin m, cost ((2^j.val:ℕ) • z) ≤ 4*R)
  have ht := track_count hm hB hw T (fun x h => hb x (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.2)
  have he (y : Y) : #{x : X | chain x = y} ≤ #T := by
    let W := (univ : Finset X).filter (fun x => chain x = y)
    by_cases hn : W.Nonempty
    · obtain ⟨a,ha⟩ := hn
      have hc (x : X) (hx : x ∈ W) : chain x = chain a :=
        (mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm
      let f := fun x : X => (x 0).val - (a 0).val
      have hh : W.image f ⊆ T := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        refine mem_filter.mpr ⟨mem_univ _, V.sub_mem (mem_band.mp (x 0).property).1
          (mem_band.mp (a 0).property).1,fun j => ?_⟩
        unfold f
        rw [← Fin.val_castSucc j,← chain_diff (hc x hx) j.castSucc]
        linarith only [cost_sub (x j.castSucc).val (a j.castSucc).val,
          (mem_band.mp (x j.castSucc).property).2,(mem_band.mp (a j.castSucc).property).2]
      have hi : Set.InjOn f W := by
        intro x hx z hz h
        funext i
        apply Subtype.ext
        have hd : (x 0).val - (a 0).val = (z 0).val - (a 0).val := h
        exact sub_left_inj.mp (show (x i).val - (a i).val = (z i).val - (a i).val by
          rw [chain_diff (hc x hx),chain_diff (hc z hz),hd])
      exact (card_image_of_injOn hi).symm.le.trans (card_le_card hh)
    · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)).le.trans (Nat.zero_le _)
  have hd : Fintype.card X ≤ Fintype.card Y * #T := by
    have h := sum_le_sum (s := univ) fun y _ => he y
    rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _),sum_const,card_univ,card_univ,
      smul_eq_mul] at h
    exact h
  simp only [X,Y,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hd
  exact le_trans (by exact_mod_cast hd)
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (#(band V (10*R)):ℝ)^m))

end Bernoulli.Spectrum
