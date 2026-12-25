module

public import Bernoulli.AlphabetCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite atom sum over structured vectors

The target vector may depend on the coefficient vector. Only the alphabet
bound, support lower bound and a collision-probability threshold enter
the estimate. The argument counts vectors before taking a union bound.
-/

@[expose] public section

namespace Bernoulli

open Finset

/-- Sum over a cover by filtered subfamilies, allowing overlaps. -/
theorem sum_cover_le {α β : Type} (s : Finset α) (u : Finset β) (f : α → ℝ)
    (R : β → α → Prop) [∀ b, DecidablePred (R b)] (M : ℝ)
    (hf : ∀ a, 0 ≤ f a) (hc : ∀ a ∈ s, ∃ b ∈ u, R b a)
    (hb : ∀ b ∈ u, ∑ a ∈ s.filter (R b), f a ≤ M) :
    ∑ a ∈ s, f a ≤ (#u:ℝ) * M := by
  calc
    _ ≤ ∑ b ∈ u, ∑ a ∈ s.filter (R b), f a := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro a ha
      obtain ⟨b,hb',he⟩ := hc a ha
      have h := single_le_sum (s := u) (f := fun b => if R b a then f a else 0)
        (fun i _ => by split <;> simp [hf]) hb'
      rwa [ite_eq_left he] at h
    _ ≤ ∑ _b ∈ u, M := sum_le_sum hb
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {G ι : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [IsAddTorsionFree G]

theorem selected_bound (V : Finset (ι → G)) (A : Finset G) (hA : (0:G) ∈ A)
    (z : (ι → G) → ι → G) {I J : Finset ι} (hd : Disjoint I J)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ A) (hs : ∀ v ∈ V, Selected I J v)
    (h0 : ∀ v ∈ V, ∃ i ∉ I ∪ J, v i ≠ 0) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (#A:ℝ)^#(I ∪ J) * (1/1024:ℝ)^#((I ∪ J)ᶜ) := by
  classical
  let S := I ∪ J
  let R := fun (r : S → G) (v : ι → G) => record S v = r
  rw [← Nat.cast_pow,← card_words (I ∪ J) A]
  refine sum_cover_le V (words S A) _ R _ (fun _ => prob_nonneg _) ?_ ?_
  · exact fun v hv => ⟨record S v,mem_words.mpr (fun i _ => hu v hv i),rfl⟩
  intro r _
  refine fiber_bound _ A hA z hd (fun v hv => hu v (mem_filter.mp hv).1) ?_
    (fun v hv => hs v (mem_filter.mp hv).1) (fun v hv => h0 v (mem_filter.mp hv).1)
  intro v hv w hw i hi
  have e1 : record S v = r := (mem_filter.mp hv).2
  have e2 : record S w = r := (mem_filter.mp hw).2
  exact congrFun (e1.trans e2.symm) ⟨i,hi⟩

/-- A support condition that does not require decidable equality on the
coefficient group. -/
def Outside (k : ℕ) (v : ι → G) : Prop :=
  ∀ S : Finset ι, #S ≤ k → ∃ i ∉ S, v i ≠ 0

theorem atom_sum_raw (V : Finset (ι → G)) (A : Finset G) (hA : (0:G) ∈ A)
    (z : (ι → G) → ι → G) (k : ℕ) (hu : ∀ v ∈ V, ∀ i, v i ∈ A)
    (hc : ∀ v ∈ V, rate^k < collision (walk v univ))
    (h0 : ∀ v ∈ V, Outside (2*k) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (4:ℝ)^Fintype.card ι * ((#A:ℝ)^(2*k) * (1/1024:ℝ)^(Fintype.card ι-2*k)) := by
  classical
  let R := fun (p : Finset ι × Finset ι) (v : ι → G) =>
    #p.1 < k ∧ #p.2 < k ∧ Disjoint p.1 p.2 ∧ Selected p.1 p.2 v
  have hn : (#(univ : Finset (Finset ι × Finset ι)):ℝ) = 4^Fintype.card ι := by
    rw [card_univ, Fintype.card_prod, Fintype.card_finset, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [← hn]
  refine sum_cover_le V univ _ R _ (fun _ => prob_nonneg _) ?_ ?_
  · intro v hv
    obtain ⟨I,J,hi,hj,hd,hs⟩ := select_two v (hc v hv)
    exact ⟨(I,J),mem_univ _,hi,hj,hd,hs⟩
  rintro ⟨I,J⟩ _
  by_cases e : #I < k ∧ #J < k ∧ Disjoint I J
  · have hIJ : #(I ∪ J) ≤ 2*k := by
      have := card_union_le I J
      omega
    refine (selected_bound _ A hA z e.2.2 (fun v hv => hu v (mem_filter.mp hv).1)
      (fun _ hv => (mem_filter.mp hv).2.2.2.2)
      (fun v hv => h0 v (mem_filter.mp hv).1 _ hIJ)).trans ?_
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · have ha : 1 ≤ #A := card_pos.mpr ⟨0,hA⟩
      exact pow_le_pow_right₀ (by exact_mod_cast ha) hIJ
    · rw [card_compl]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hIJ _)
  · have hx : V.filter (R (I,J)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨h1,h2,h3,_⟩ := (mem_filter.mp hv).2
      exact e ⟨h1,h2,h3⟩
    rw [hx,sum_empty]
    positivity

theorem atom_sum (V : Finset (ι → G)) (A : Finset G) (hA : (0:G) ∈ A)
    (z : (ι → G) → ι → G) (k : ℕ) (hu : ∀ v ∈ V, ∀ i, v i ∈ A)
    (hc : ∀ v ∈ V, rate^k < collision (walk v univ))
    (h0 : ∀ v ∈ V, Outside (2*k) v)
    (hk : 4*k ≤ Fintype.card ι) (hsize : (#A)^(2*k) ≤ 2^Fintype.card ι) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤ (1/4:ℝ)^Fintype.card ι := by
  refine (atom_sum_raw V A hA z k hu hc h0).trans ?_
  have hc' : (1/1024:ℝ)^(Fintype.card ι-2*k) ≤ (1/32:ℝ)^Fintype.card ι := by
    rw [show (1/1024:ℝ) = (1/32)^2 by norm_num, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hs : (#A:ℝ)^(2*k) ≤ 2^Fintype.card ι := by exact_mod_cast hsize
  calc
    _ ≤ (4:ℝ)^Fintype.card ι * (2^Fintype.card ι * (1/32:ℝ)^Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs hc' (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow]; norm_num

end Bernoulli
