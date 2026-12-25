module

public import Bernoulli.SmallDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost periods over cyclic groups

The remaining coefficients must generate the whole group. This rules
out confinement to proper subgroups even at composite moduli.
-/

@[expose] public section

namespace Bernoulli

open Finset
open scoped Pointwise

variable {Ω : Type} [Fintype Ω] {q : ℕ} [NeZero q]

theorem mod_growth (f : Ω → ZMod q) {S : Finset (ZMod q)} (hz : 0 ∈ S) (hS : Fills S)
    {d : ℝ} (hs : ∀ t ∈ S, collision f - corr f t ≤ d) (k : ℕ) :
    ∃ D : Finset (ZMod q), S ⊆ D ∧ (D = univ ∨ (3/2:ℝ)^k * #S ≤ #D) ∧
      ∀ t ∈ D, collision f - corr f t ≤ 4^k * d := by
  induction k with
  | zero => exact ⟨S,Subset.refl _,Or.inr (by simp),by simpa using hs⟩
  | succ k ih =>
    obtain ⟨D,hsub,hD,h⟩ := ih
    have hinc := subset_sub_self (hsub hz)
    refine ⟨D-D,hsub.trans hinc,?_,?_⟩
    · rcases hD with he|he
      · exact Or.inl (eq_univ_of_forall fun x => hinc (he.symm ▸ mem_univ x))
      by_cases hg : 2 * #(D-D) < 3 * #D
      · exact Or.inl (eq_univ_of_forall (hS _ (hsub.trans hinc)
          fun _ hx _ hy => sub_closed hg hx hy))
      have hh : (3:ℝ) * #D ≤ 2 * #(D-D) := by exact_mod_cast not_lt.mp hg
      right
      rw [pow_succ]
      linarith only [he,hh]
    intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    have e := corr_triangle f a (-b)
    rw [corr_neg,← sub_eq_add_neg] at e
    rw [pow_succ]
    linarith only [e,h a ha,h b hb]

theorem mod_alphabet_bound [Nonempty Ω] (f : Ω → ZMod q) (A : Finset (ZMod q)) (hz : 0 ∈ A)
    (h : Fills (alphabet A f)) (hrich : 2 < (q:ℝ) * collision f) :
    (#(alphabet A f) : ℝ) * collision f ≤ 1/64 := by
  obtain ⟨D,_,hD,ht⟩ := mod_growth f (mem_alphabet.mpr ⟨hz,near_zero f⟩) h
    (d := collision f / 33554432) (fun _ ht => (mem_alphabet.mp ht).2) 12
  have ha : (#D : ℝ) * (collision f / 2) ≤ 1 := by
    calc
      _ = ∑ _t ∈ D, collision f / 2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ D, corr f t := by
        apply sum_le_sum
        intro t h'
        linarith only [ht t h']
      _ ≤ 1 := by simp_rw [corr_eq_atom]; exact atom_sum_le_one _ _
  rcases hD with he|he
  · rw [he,card_univ,ZMod.card] at ha
    linarith only [hrich,ha]
  have hh := mul_le_mul_of_nonneg_right he (collision_nonneg f)
  linarith only [hh,ha]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The unrecorded values generate the full group. -/
def OutsideSpan (S : Finset ι) (v : ι → ZMod q) : Prop :=
  Fills ((Sᶜ).image v)

def Wide (l : ℕ) (v : ι → ZMod q) : Prop :=
  ∀ S : Finset ι, #S ≤ l → OutsideSpan S v

theorem wide_of_outside {p l : ℕ} [Fact p.Prime] {v : ι → ZMod p} (hv : Outside l v) :
    Wide l v := by
  intro S hs
  obtain ⟨i,hi,he⟩ := hv S hs
  exact fills_unit (mem_image_of_mem _ (mem_compl.mpr hi)) (isUnit_iff_ne_zero.mpr he)

theorem mod_fiber_alphabet (V : Finset (ι → ZMod q)) (A : Finset (ZMod q)) (hA : (0:ZMod q) ∈ A)
    {S I J : Finset ι} (hS : S ⊆ I ∪ J)
    (hu : ∀ v ∈ V, ∀ i, v i ∈ A) (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ I ∪ J, v i = w i)
    (hs : ∀ v ∈ V, ∀ i ∉ I ∪ J, Near (walk v S) (v i))
    {w : ι → ZMod q} (hw : w ∈ V) (h0 : OutsideSpan (I ∪ J) w)
    (hrich : 2 < (q:ℝ) * collision (walk w S)) :
    (#V:ℝ) * (collision (walk w S)) ^ #((I ∪ J)ᶜ) ≤ (1/64:ℝ) ^ #((I ∪ J)ᶜ) := by
  let D := alphabet A (walk w S)
  have hd (v : ι → ZMod q) (hv : v ∈ V) (i : ι) (hi : i ∉ I ∪ J) : v i ∈ D := by
    have hf := walk_congr (v := v) (w := w) (I := S) fun j hj => he v hv w hw j (hS hj)
    exact mem_alphabet.mpr ⟨hu v hv i, hf ▸ hs v hv i hi⟩
  have hc : Fills D := by
    apply Fills.mono h0
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hd w hw i (mem_compl.mp hi)
  have hv := fiber_size V (I ∪ J) D he hd
  calc
    _ ≤ (#D:ℝ)^#((I ∪ J)ᶜ) * collision (walk w S)^#((I ∪ J)ᶜ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hv)
        (pow_nonneg (collision_nonneg _) _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (collision_nonneg _))
        (mod_alphabet_bound (walk w S) A hA hc hrich) _

/-- Each fiber with many unrecorded coordinates has large collision
probabilities throughout, or a small enough set of possible words. -/
def Controlled (V : Finset (ι → ZMod q)) : Prop :=
  ∀ W ⊆ V, ∀ S : Finset ι, Fintype.card ι ≤ 2 * #(Sᶜ) →
    (∀ v ∈ W, ∀ w ∈ W, ∀ i ∈ S, v i = w i) →
    (∀ v ∈ W, 2 < (q:ℝ) * collision (walk v univ)) ∨
      (#W:ℝ) ≤ ((q:ℝ)/2048) ^ #(Sᶜ)

omit [NeZero q] in
theorem Controlled.subset {V U : Finset (ι → ZMod q)} (h : Controlled V)
    (hu : U ⊆ V) : Controlled U :=
  fun W hw => h W (hw.trans hu)

theorem controlled_fiber (V : Finset (ι → ZMod q)) (hc : Controlled V)
    {S U : Finset ι} (hS : S ⊆ U) (hn : Fintype.card ι ≤ 2 * #(Uᶜ))
    (he : ∀ v ∈ V, ∀ w ∈ V, ∀ i ∈ U, v i = w i)
    (hs : ∀ v ∈ V, ∀ i ∉ U, Near (walk v S) (v i))
    {w : ι → ZMod q} (hw : w ∈ V) (h0 : OutsideSpan U w) :
    (#V:ℝ) * (collision (walk w S)) ^ #(Uᶜ) ≤ (1/64:ℝ) ^ #(Uᶜ) := by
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
