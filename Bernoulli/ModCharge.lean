module

public import Bernoulli.ModPeriods
import Mathlib.Tactic.Positivity

/-!
# Summing modular atoms for vectors with many additive coincidences
-/

@[expose] public section

namespace Bernoulli

open Finset

section
variable {q : ℕ} [NeZero q] {ι : Type} [DecidableEq ι] {I J L R : Finset ι}

def modAddress (e : I ≃ J) (v : ι → ZMod q) : Address q I :=
  (fun i => v i.val, fun i => v (e i).val)

omit [NeZero q] in
theorem mod_fixed_address (e : I ≃ J) {v w : ι → ZMod q}
    (he : modAddress e v = modAddress e w) :
    ∀ i ∈ I ∪ J, v i = w i := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact congrFun (congrArg Prod.fst he) ⟨i,hi⟩
  · have h := congrFun (congrArg Prod.snd he) (e.symm ⟨i,hi⟩)
    simpa only [modAddress,Equiv.apply_symm_apply] using h

variable [Fintype ι]

theorem mod_rect_bound (x y a b : ι → ZMod q) :
    prob (fun s : ι × ι → Bool =>
      (∀ i, ∑ j, pick (y j) (s (i,j)) = a i) ∧
      (∀ j, ∑ i, pick (x i) (s (i,j)) = b j)) ≤ bothCost x y := by
  have he (u : Bool) (v : ZMod q) : fieldBit u * v = pick v u := by
    cases u <;> simp [fieldBit]
  simpa only [he] using rect_bound x y a b

theorem mod_inside_probability (e : I ≃ J) (hd : Disjoint I J) (v z : ι → ZMod q) (A : Sample ι) :
    prob (fun t => Equations v z (insideFlip e t A)) ≤ addressCost (modAddress e v) := by
  let x := fun i : I => v i.val
  let y := fun j : I => v (e j).val
  let a := fun i : I => z i.val - walk v (univ \ J) (row i.val A)
  let b := fun j : I => z (e j).val - walk v (univ \ I) (row (e j).val A)
  refine le_trans ?_ (mod_rect_bound x y a b)
  rw [← prob_equiv (insideRead e A) (Q := fun s =>
    (∀ i, ∑ j, pick (y j) (s (i,j)) = a i) ∧ (∀ j, ∑ i, pick (x i) (s (i,j)) = b j))
    (P := fun t =>
    (∀ i, ∑ j, pick (y j) (insideRead e A t (i,j)) = a i) ∧
      (∀ j, ∑ i, pick (x i) (insideRead e A t (i,j)) = b j)) (fun _ => Iff.rfl)]
  exact prob_mono fun t => inside_equations e hd v z A t

theorem mod_charge_fiber (V : Finset (ι → ZMod q)) (z : (ι → ZMod q) → ι → ZMod q)
    (e : I ≃ J) (hd : Disjoint I J) (hl : L ⊆ I) (hr : R ⊆ J)
    (hn : Fintype.card ι ≤ 2 * #((I ∪ J)ᶜ)) (p : Address q I) (ha : ∀ v ∈ V, modAddress e v = p)
    (hu : Controlled V) (hs : ∀ v ∈ V, Selected L R v)
    (h0 : ∀ v ∈ V, OutsideSpan (I ∪ J) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (1/64:ℝ)^#((I ∪ J)ᶜ) * addressCost p := by
  have hc : 0 ≤ addressCost p := prob_nonneg _
  rcases V.eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,sum_empty]
    positivity
  have he (v) (hv : v ∈ V) (v') (hv' : v' ∈ V) :=
    mod_fixed_address e ((ha _ hv).trans (ha _ hv').symm)
  have hsub : L ∪ R ⊆ I ∪ J := union_subset_union hl hr
  have hs' (v) (hv : v ∈ V) (i) (hi : i ∉ I ∪ J) :=
    hs v hv i (mt (@hsub i) hi)
  calc
    _ ≤ ∑ _v ∈ V, (rowBound w L R)^#((I ∪ J)ᶜ) * addressCost p := by
      apply sum_le_sum
      intro v hv
      rw [← ha v hv,← same_rowBound (I := L) (J := R) (v := v) (w := w)
        (fun i hi => he v hv w hw i (hsub hi))]
      exact seeded_via e hd hl hr v (z v) (prob_nonneg _) (mod_inside_probability e hd v (z v))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,rowBound]
      apply mul_le_mul_of_nonneg_right _ hc
      rcases le_total (collision (walk w L)) (collision (walk w R)) with h|h
      · rw [max_eq_right h]
        exact controlled_fiber V hu (hr.trans subset_union_right) hn he
          (fun v hv i hi => (hs' v hv i hi).2) hw (h0 w hw)
      · rw [max_eq_left h]
        exact controlled_fiber V hu (hl.trans subset_union_left) hn he
          (fun v hv i hi => (hs' v hv i hi).1) hw (h0 w hw)

/-- The cost of the inner square at a given modulus. -/
def Costed (q l : ℕ) [NeZero q] : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = l →
    ∑ p : (κ → ZMod q) × (κ → ZMod q), bothCost p.1 p.2 ≤ 2 * 4^l

theorem mod_charge_selection {l : ℕ} (h : Costed q l) (hn : 4*l ≤ Fintype.card ι)
    (V : Finset (ι → ZMod q)) (z : (ι → ZMod q) → ι → ZMod q)
    (hd : Disjoint L R) (hl : #L ≤ l) (hr : #R ≤ l)
    (hu : Controlled V) (hs : ∀ v ∈ V, Selected L R v)
    (h0 : ∀ v ∈ V, Wide (2*l) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (1/64:ℝ)^(Fintype.card ι-2*l) * (2 * 4^l) := by
  classical
  obtain ⟨I,J,hL,hR,hIJ,hi,hj⟩ := pad_disjoint (l := l) (by omega) hd hl hr
  have hsize : #(I ∪ J) = 2*l := by rw [card_union_of_disjoint hIJ,hi,hj,two_mul]
  have hsize' : Fintype.card I = l := (Fintype.card_coe I).trans hi
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [hi,hj])
  rw [← sum_fiberwise V (modAddress e)]
  calc
    _ ≤ ∑ p : Address q I, (1/64:ℝ)^#((I ∪ J)ᶜ) * addressCost p := by
      apply sum_le_sum
      intro p _
      refine mod_charge_fiber _ z e hIJ hL hR (by rw [card_compl,hsize]; omega) p (fun _ hv => (mem_filter.mp hv).2)
        (hu.subset (filter_subset _ _)) (fun _ hv => hs _ (mem_filter.mp hv).1) ?_
      exact fun _ hv => h0 _ (mem_filter.mp hv).1 _ hsize.le
    _ ≤ _ := by
      rw [← mul_sum,card_compl,hsize]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h I hsize'

theorem mod_charged_sum {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ℕ}
    [NeZero q] (h : Costed q k) (hn : 4*k ≤ Fintype.card ι)
    (V : Finset (ι → ZMod q)) (z : (ι → ZMod q) → ι → ZMod q)
    (hu : Controlled V) (hc : ∀ v ∈ V, rate^k < collision (walk v univ))
    (h0 : ∀ v ∈ V, Wide (2*k) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (4:ℝ)^Fintype.card ι * ((1/64:ℝ)^(Fintype.card ι-2*k) * (2 * 4^k)) := by
  classical
  let R := fun (p : Finset ι × Finset ι) (v : ι → ZMod q) =>
    #p.1 < k ∧ #p.2 < k ∧ Disjoint p.1 p.2 ∧ Selected p.1 p.2 v
  have hcount : (#(univ : Finset (Finset ι × Finset ι)):ℝ) = 4^Fintype.card ι := by
    rw [card_univ, Fintype.card_prod, Fintype.card_finset, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [← hcount]
  refine sum_cover_le V univ _ R _ (fun _ => prob_nonneg _) ?_ ?_
  · intro v hv
    obtain ⟨I,J,hi,hj,hd,hs⟩ := select_two v (hc v hv)
    exact ⟨(I,J),mem_univ _,hi,hj,hd,hs⟩
  rintro ⟨I,J⟩ _
  by_cases e : #I < k ∧ #J < k ∧ Disjoint I J
  · exact mod_charge_selection h hn _ z e.2.2 e.1.le e.2.1.le
      (hu.subset (filter_subset _ _)) (fun _ hv => (mem_filter.mp hv).2.2.2.2)
      (fun _ hv => h0 _ (mem_filter.mp hv).1)
  · have hx : V.filter (R (I,J)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨h1,h2,h3,_⟩ := (mem_filter.mp hv).2
      exact e ⟨h1,h2,h3⟩
    rw [hx,sum_empty]
    positivity

end

theorem cyclic_cost {k n : ℕ} (hk : 0 < k) (hn : 12*k ≤ n) :
    (4:ℝ)^n * ((1/64:ℝ)^(n-2*k) * (2 * 4^k)) ≤ (1/4:ℝ)^n := by
  have h1 : (1/64:ℝ)^(n-2*k) ≤ (1/32:ℝ)^n := by
    rw [show (1/64:ℝ) = (1/2)^6 by norm_num,show (1/32:ℝ) = (1/2)^5 by norm_num,
      ← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : 2 * (4:ℝ)^k ≤ 2^n := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ (4:ℝ)^n)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  norm_num

variable {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem field_costed {m l : ℕ} (h : FieldRange q m) (hk : 40000*m ≤ l) : Costed q l := by
  intro κ _ _ he
  subst l
  exact both_sum_bound h hk

/-- The probability that two independent bit sums agree is large. -/
def Rich (m : ℕ) (v : ι → ZMod q) : Prop :=
  (1/2:ℝ)^(2*m) ≤ collision (walk v univ)

theorem Rich.nonsaturated {m : ℕ} (h : FieldRange q m) {v : ι → ZMod q}
    (hv : Rich m v) : 2 < (q:ℝ) * collision (walk v univ) := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg q))
  rw [div_pow,one_pow,← div_eq_mul_one_div,lt_div_iff₀ (by positivity),mul_comm,← pow_succ]
  have hp := h.1
  exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
    (show 2*m+1 < 4*m by omega)).trans_le (by exact_mod_cast h.2.1)

theorem Rich.large {m : ℕ} {v : ι → ZMod q} (hv : Rich m v) :
    rate ^ seedSize m < collision (walk v univ) := by
  rw [seedSize,pow_mul]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (pow_nonneg rate_pos.le _) rate_batch _) ?_
  refine lt_of_lt_of_le ?_ hv
  rw [pow_add]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

theorem rich_atom_sum {m : ℕ} (h : FieldRange q m)
    (hn : 2 * seedSize m ≤ Fintype.card ι / 128)
    (V : Finset (ι → ZMod q)) (z : (ι → ZMod q) → ι → ZMod q)
    (hv : ∀ v ∈ V, Rich m v) (hs : ∀ v ∈ V, Outside (Fintype.card ι / 128) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤ (1/4:ℝ)^Fintype.card ι := by
  have hk : 40000*m ≤ seedSize m := by unfold seedSize batch; omega
  have hm := h.1
  exact (mod_charged_sum (field_costed h hk) (by omega) V z (fun _ hw _ _ _ => Or.inl fun _ ha => (hv _ (hw ha)).nonsaturated h)
    (fun _ ha => (hv _ ha).large) (fun v ha S hS => wide_of_outside (hs v ha) S (hS.trans hn))).trans
      (cyclic_cost (by omega) (by omega))

end Bernoulli
