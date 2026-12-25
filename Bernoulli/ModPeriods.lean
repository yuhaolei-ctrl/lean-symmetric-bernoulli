module

public import Bernoulli.Deep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost periods over a prime field

The Cauchy-Davenport bound may saturate at the size of the field.
A large collision probability excludes this case.
-/

@[expose] public section

namespace Bernoulli

open Finset
open scoped Pointwise

variable {Ω : Type} [Fintype Ω] {q : ℕ} [Fact q.Prime]

theorem mod_growth (f : Ω → ZMod q) {S : Finset (ZMod q)} (hS : 2 ≤ #S) {d : ℝ}
    (hs : ∀ t ∈ S, collision f - corr f t ≤ d) (k : ℕ) :
    ∃ D : Finset (ZMod q), min q (2^k * (#S - 1) + 1) ≤ #D ∧
      ∀ t ∈ D, collision f - corr f t ≤ 4^k * d := by
  classical
  induction k with
  | zero => exact ⟨S, by simp only [pow_zero,one_mul]; omega, by simpa using hs⟩
  | succ k ih =>
    obtain ⟨D,hD,h⟩ := ih
    have hq := (Fact.out : q.Prime).pos
    have hne : D.Nonempty := card_pos.mp (by omega)
    refine ⟨D+D,?_,?_⟩
    · have hl := ZMod.cauchy_davenport (Fact.out : q.Prime) hne hne
      rw [pow_succ, mul_right_comm _ 2]
      omega
    · intro t ht
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
      have e := corr_triangle f a b
      rw [pow_succ]
      linarith only [e,h a ha,h b hb]

/-- If there are at least two almost periods, their number times the
collision probability is small. -/
theorem mod_periods [Nonempty Ω] (f : Ω → ZMod q) {S : Finset (ZMod q)} (hS : 2 ≤ #S)
    {d : ℝ} (hs : ∀ t ∈ S, collision f - corr f t ≤ d) (k : ℕ)
    (hk : 4^k * d ≤ collision f / 2) (hrich : 2 < (q:ℝ) * collision f) :
    (#S : ℝ) * collision f ≤ 4 / 2^k := by
  obtain ⟨D,hD,h⟩ := mod_growth f hS hs k
  have ha : (#D : ℝ) * (collision f / 2) ≤ 1 := by
    calc
      _ = ∑ _t ∈ D, collision f / 2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ D, corr f t := by
        apply sum_le_sum
        intro t ht
        linarith only [h t ht, hk]
      _ ≤ 1 := by simp_rw [corr_eq_atom]; exact atom_sum_le_one _ _
  have hlt : #D < q := by
    by_contra! hge
    have hh := mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ (#D:ℝ) by exact_mod_cast hge)
      (collision_nonneg f)
    linarith only [ha,hrich,hh]
  have hn : 2^k * #S ≤ 2 * #D := by
    calc
      _ ≤ 2^k * (2 * (#S - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2^k * (#S - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (by omega)
  have hr : (2:ℝ)^k * (#S:ℝ) ≤ 2 * (#D:ℝ) := by exact_mod_cast hn
  have hp := mul_le_mul_of_nonneg_right hr (collision_nonneg f)
  rw [le_div_iff₀ (by positivity)]
  linarith only [ha,hp]

theorem mod_alphabet_bound [Nonempty Ω] (f : Ω → ZMod q) (A : Finset (ZMod q))
    (h : 2 ≤ #(alphabet A f)) (hrich : 2 < (q:ℝ) * collision f) :
    (#(alphabet A f) : ℝ) * collision f ≤ 1/1024 := by
  have he := mod_periods f h (d := collision f / 33554432)
    (fun _ ht => (mem_alphabet.mp ht).2) 12 (by norm_num; linarith) hrich
  norm_num at he
  exact he

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mod_fiber_alphabet (V : Finset (ι → ZMod q)) (A : Finset (ZMod q)) (hA : (0:ZMod q) ∈ A)
    {S I J : Finset ι} (hS : S ⊆ I ∪ J)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ A) (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ I ∪ J, v i = w i)
    (hs : ∀ v ∈ V, ∀ i ∉ I ∪ J, Near (walk v S) (v i))
    {w : ι → ZMod q} (hw : w ∈ V) (h0 : ∃ i ∉ I ∪ J, w i ≠ 0)
    (hrich : 2 < (q:ℝ) * collision (walk w S)) :
    (#V:ℝ) * (collision (walk w S)) ^ #((I ∪ J)ᶜ) ≤ (1/1024:ℝ) ^ #((I ∪ J)ᶜ) := by
  let D := alphabet A (walk w S)
  have hd (v : ι → ZMod q) (hv : v ∈ V) (i : ι) (hi : i ∉ I ∪ J) : v i ∈ D := by
    have hf := walk_congr (v := v) (w := w) (I := S) fun j hj => he v hv w hw j (hS hj)
    exact mem_alphabet.mpr ⟨hu v hv i, hf ▸ hs v hv i hi⟩
  obtain ⟨i,hi,hwi⟩ := h0
  have hc : 2 ≤ #D := by
    have hz : (0:ZMod q) ∈ D := mem_alphabet.mpr ⟨hA, near_zero _⟩
    by_contra! h
    exact hwi (card_le_one.mp (by omega) _ (hd w hw i hi) _ hz)
  have hv := fiber_size V (I ∪ J) D he hd
  calc
    _ ≤ (#D:ℝ)^#((I ∪ J)ᶜ) * collision (walk w S)^#((I ∪ J)ᶜ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hv)
        (pow_nonneg (collision_nonneg _) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (collision_nonneg _))
        (mod_alphabet_bound (walk w S) A hc hrich) _

/-- Each fiber with many unrecorded coordinates has large collision
probabilities throughout, or a small enough set of possible words. -/
def Controlled (V : Finset (ι → ZMod q)) : Prop :=
  ∀ W ⊆ V, ∀ S : Finset ι, Fintype.card ι ≤ 2 * #(Sᶜ) →
    (∀ v ∈ W, ∀ w ∈ W, ∀ i ∈ S, v i = w i) →
    (∀ v ∈ W, 2 < (q:ℝ) * collision (walk v univ)) ∨
      (#W:ℝ) ≤ ((q:ℝ)/2048) ^ #(Sᶜ)

theorem Controlled.subset {V U : Finset (ι → ZMod q)} (h : Controlled V)
    (hu : U ⊆ V) : Controlled U :=
  fun W hw => h W (hw.trans hu)

theorem controlled_fiber (V : Finset (ι → ZMod q)) (hc : Controlled V)
    {S U : Finset ι} (hS : S ⊆ U) (hn : Fintype.card ι ≤ 2 * #(Uᶜ))
    (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ U, v i = w i)
    (hs : ∀ v ∈ V, ∀ i ∉ U, Near (walk v S) (v i))
    {w : ι → ZMod q} (hw : w ∈ V) (h0 : ∃ i ∉ U, w i ≠ 0) :
    (#V:ℝ) * (collision (walk w S)) ^ #(Uᶜ) ≤ (1/1024:ℝ) ^ #(Uᶜ) := by
  by_cases hr : 2 < (q:ℝ) * collision (walk w S)
  · simpa only [union_empty] using
      mod_fiber_alphabet V univ (mem_univ 0) (I := U) (J := ∅) (S := S)
        (by simpa only [union_empty] using hS) (fun _ _ _ => mem_univ _)
        (by simpa only [union_empty] using he) (by simpa only [union_empty] using hs) hw
        (by simpa only [union_empty] using h0) hr
  rcases hc V (Subset.refl V) U hn he with h|h
  · exact (hr ((h w hw).trans_le (mul_le_mul_of_nonneg_left
      (walk_antitone w (subset_univ S)) (by positivity)))).elim
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg (collision_nonneg _) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (collision_nonneg _))
    (by linarith only [not_lt.mp hr]) _

end Bernoulli
