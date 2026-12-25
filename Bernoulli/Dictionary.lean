module

public import Bernoulli.DictAtom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing generators with too many smooth coordinates

The dictionary also allows a multiplier of absolute value up to
two raised to a small constant times the dimension.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Filter

noncomputable def dictionary (n : ℕ) : Finset ℤ :=
  ((box (2^dictBits n)) ×ˢ (Nat.smoothNumbersUpTo n.factorial (roughStart n))).image
    fun z => z.1 * (z.2 : ℤ)

variable {n q : ℕ}

theorem roughStart_prime (n : ℕ) : (roughStart n).Prime := Nat.prime_nth_prime _

theorem dictionary_mem {b : ℤ} {x : ℕ} (hb : |b| ≤ ((2^dictBits n:ℕ):ℤ))
    (hx : x ≤ n.factorial) (hs : x ∈ Nat.smoothNumbers (roughStart n)) :
    b * (x:ℤ) ∈ dictionary n :=
  mem_image.mpr ⟨(b,x),mem_product.mpr ⟨mem_box.mpr hb,
    Nat.mem_smoothNumbersUpTo.mpr ⟨hx,hs⟩⟩,rfl⟩

theorem dictionary_box (n : ℕ) : box (2^dictBits n) ⊆ dictionary n := by
  intro b hb
  have hs : 1 ∈ Nat.smoothNumbers (roughStart n) := by simp [Nat.mem_smoothNumbers]
  simpa using dictionary_mem (mem_box.mp hb) (Nat.factorial_pos n) hs

theorem dictionary_zero (n : ℕ) : 0 ∈ dictionary n := dictionary_box n (zero_box _)

theorem dictionary_card (hn : 16 ≤ dictBits n) : 16384 * #(dictionary n) ≤ 2^(4*dictBits n) := by
  unfold dictionary
  refine (Nat.mul_le_mul_left _ card_image_le).trans ?_
  rw [card_product,card_box]
  have hb : 2 * 2^dictBits n + 1 ≤ 2^(dictBits n + 2) := by
    rw [pow_add]
    have : 0 < 2^dictBits n := by positivity
    omega
  refine (Nat.mul_le_mul_left 16384 (Nat.mul_le_mul hb (dict_smooth (by omega)))).trans ?_
  rw [show 16384 = (2:ℕ)^14 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def unusual (u : Fin n → ℤ) : Finset (Fin n) :=
  univ.filter fun i => u i ∉ dictionary n

@[simp] theorem mem_unusual {u : Fin n → ℤ} {i : Fin n} :
    i ∈ unusual u ↔ u i ∉ dictionary n := by simp [unusual]

def MostlySmooth (A : Sample (Fin n)) : Prop :=
  ¬TrivialRows A ∧ ∃ u : Fin n → ℤ, Generator A u ∧ 16 * #(unusual u) ≤ n

theorem generator_listed [Fact q.Prime] {u : Fin n → ℤ} (hu : 16 * #(unusual u) ≤ n) :
    Listed ((dictionary n).image (fun r : ℤ => (r:ZMod q))) (fun i => (u i:ZMod q)) := by
  unfold Listed
  rw [Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hu
  intro i hi
  exact mem_unusual.mpr fun hm => (mem_filter.mp hi).2 (mem_image_of_mem _ hm)

theorem mostly_smooth_bound (hn : 16 ≤ dictBits n) :
    prob (MostlySmooth (n := n)) ≤ (9/20:ℝ)^n + (1/4:ℝ)^n := by
  obtain ⟨q,hq,h,_⟩ := field_exists (by omega : 0 < dictBits n)
  have : Fact q.Prime := ⟨hq⟩
  let D := (dictionary n).image (fun r : ℤ => (r:ZMod q))
  have hd : 16384 * #D ≤ q :=
    (Nat.mul_le_mul_left _ card_image_le).trans ((dictionary_card hn).trans h.2.1)
  have hs : 2 * seedSize (3*dictBits n) ≤ Fintype.card (Fin n) / 128 := by
    rw [Fintype.card_fin]
    unfold seedSize batch dictBits at *
    omega
  have ht := listed_null_bound h hs D hd
  rw [Fintype.card_fin] at ht
  refine le_trans ?_ ht
  apply prob_mono
  rintro A ⟨hA,u,hu,hc⟩
  exact ⟨hA,_,hu.nonzero_mod q,generator_listed hc,hu.mod_null⟩

theorem mostly_smooth_eventual :
    ∀ᶠ n in atTop, prob (MostlySmooth (n := n)) ≤ (9/20:ℝ)^n + (1/4:ℝ)^n := by
  filter_upwards [eventually_ge_atTop 17592186044416] with n hn
  exact mostly_smooth_bound (by unfold dictBits; omega)

end Bernoulli
