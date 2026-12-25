module

public import Bernoulli.ModCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular vectors with a large product of small-mean weights

A fiber of words with fixed recorded entries is small once the product
is large. This pays for the case when sumset growth fills the field.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m : ℕ} [Fact q.Prime]

theorem controlled_product (f : ZMod q → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (ha : ∑ x, f x ≤ (q:ℝ)/8192) (V : Finset (ι → ZMod q))
    (hv : ∀ v ∈ V, (1/2:ℝ)^Fintype.card ι ≤ ∏ i, f (v i)) :
    Controlled V := by
  classical
  intro W hw S hn he
  right
  let T := Sᶜ
  let F (x : T → ZMod q) := ∏ i, f (x i)
  have hi : Set.InjOn (record T : (ι → ZMod q) → _) ↑W := by
    intro v hv' w hw' h
    funext i
    by_cases hS : i ∈ S
    · exact he v hv' w hw' i hS
    · exact congrFun h ⟨i,mem_compl.mpr hS⟩
  have hb (v) (h : v ∈ W) : (1/2:ℝ)^Fintype.card ι ≤ F (record T v) := by
    refine (hv v (hw h)).trans ?_
    change ∏ i, f (v i) ≤ ∏ i : T, f (v i.val)
    refine le_trans ?_ (prod_finset_coe (fun i => f (v i)) T).symm.le
    rw [← prod_mul_prod_compl S (fun i => f (v i))]
    have hl : ∏ i ∈ S, f (v i) ≤ ∏ _i ∈ S, (1:ℝ) :=
      prod_le_prod₀ (fun _ _ => h0 _) (fun _ _ => h1 _)
    rw [prod_const_one] at hl
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => h0 _) hl
  have ht : ∑ x, F x = (∑ x, f x)^#T := by
    have e := prod_univ_sum (fun _ : T => (univ : Finset (ZMod q))) (fun _ => f)
    rw [Fintype.piFinset_univ,prod_const,card_univ,Fintype.card_coe] at e
    exact e.symm
  have hp : (#W:ℝ) * (1/2:ℝ)^Fintype.card ι ≤ ((q:ℝ)/8192)^#T := by
    calc
      _ = ∑ _v ∈ W, (1/2:ℝ)^Fintype.card ι := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, F (record T v) := sum_le_sum hb
      _ = ∑ x ∈ W.image (record T), F x := (sum_image hi).symm
      _ ≤ ∑ x, F x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => prod_nonneg fun _ _ => h0 _)
      _ ≤ _ := ht.trans_le (pow_le_pow_left₀ (sum_nonneg fun _ _ => h0 _) ha _)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1/2)^Fintype.card ι by positivity)
  refine hp.trans ?_
  rw [show (q:ℝ)/8192 = (q:ℝ)/2048 * (1/2)^2 by ring,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    (by positivity)

theorem field_rich (h : FieldRange q m) (v : ι → ZMod q) : Rich (3*m) v := by
  have hc := collision_card (walk v univ) (s := univ) (fun _ => mem_univ _)
  rw [card_univ,ZMod.card] at hc
  rw [Rich,div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm]
  have he : q ≤ 2^(2*(3*m)) := h.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (collision_nonneg _))

theorem controlled_atom_sum (h : FieldRange q m)
    (hn : 2 * seedSize (3*m) ≤ Fintype.card ι / 128)
    (V : Finset (ι → ZMod q)) (z : (ι → ZMod q) → ι → ZMod q)
    (hv : Controlled V) (hs : ∀ v ∈ V, Outside (Fintype.card ι / 128) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤ (1/4:ℝ)^Fintype.card ι := by
  have hk : 40000*m ≤ seedSize (3*m) := by unfold seedSize batch; omega
  have hm := h.1
  exact (mod_charged_sum h (by omega) hk V z hv
    (fun _ _ => (field_rich h _).large) (fun v ha S hS => hs v ha S (hS.trans hn))).trans
      (charged_cost (by omega) (by omega))

end Bernoulli
