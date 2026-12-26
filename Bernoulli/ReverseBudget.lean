module

public import Bernoulli.SuccessiveGrams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total entropy loss in the reverse count
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}
variable {w : Unit ⊕ I → ℤ} {a : ℤ} {x y : I → ℤ}

variable {U : J → Unit ⊕ I → ℤ} {V : J → I → ℤ} {s : J → Fin n → Bool}
variable {B : Sample (Fin n)} {C : Mat (Unit ⊕ Fin n)} {E : Mat (Unit ⊕ Unit ⊕ Fin n)}
variable {P Q T : Matrix J J ℝ} {R : Matrix (Fin n) (Fin n) ℝ}

def radius (n : ℕ) := (n+1)^200

abbrev Ticket (A : Mat I) (g n : ℕ) := Code A g × bins (radius n) × bins (radius n)

theorem bin_log (hz : Zone n l u) :
    log (Fintype.card (bins (radius n))) ≤ 201*band n u 2 := by
  rw [Fintype.card_coe,bin_card]
  have h : 10 ≤ n := by have := hz.huge; omega
  have he : 8*radius n+3 ≤ (n+1)^201 := by
    rw [pow_succ]
    have hp := Nat.mul_le_mul_left (radius n) (by omega : 11 ≤ n+1)
    have hh : 0 < radius n := by unfold radius; positivity
    change 8*radius n+3 ≤ radius n*(n+1)
    omega
  have he' := log_le_log (by positivity) (Nat.cast_le.mpr he)
  rw [Nat.cast_pow,log_pow,Nat.cast_add n 1,Nat.cast_one] at he'
  norm_num only [Nat.cast_ofNat] at he'
  linarith only [he',hz.band_log (i := 2) (by decide)]

theorem ticket_cost (hz : Zone n l u) (hg : g ≤ limit n u)
    (hd : #A.det.natAbs.divisors ≤ 2^slots n u 3) :
    log (Fintype.card (Ticket A g n)) ≤ band n u 1 := by
  rw [Fintype.card_prod,Fintype.card_prod (bins (radius n)) (bins (radius n)),
    Nat.cast_mul,Nat.cast_mul]
  by_cases he : Fintype.card (Code A g) = 0
  · rw [he,Nat.cast_zero,zero_mul,log_zero]
    exact band_pos _ _ _
  have hh : Fintype.card (bins (radius n)) ≠ 0 := by
    rw [Fintype.card_coe,bin_card]
    omega
  have h1 := Nat.cast_ne_zero (R := ℝ) |>.mpr he
  have h2 := Nat.cast_ne_zero (R := ℝ) |>.mpr hh
  rw [Real.log_mul h1 (mul_ne_zero h2 h2),Real.log_mul h2 h2]
  have ht := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))
    (Nat.cast_le.mpr (code_cost hz hg hd))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at ht
  have hs : (slots n u 2:ℝ)*log 2 ≤ band n u 2 :=
    (mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9])).trans
      (slots_le _ _ _)
  have hi := hz.band_step 1
  norm_num only [Nat.reduceAdd] at hi
  linarith only [ht,hs,bin_log hz,hi,band_pos n u 2]

theorem gram_base (B : Sample (Fin n)) (s : J → Fin n → Bool) (i j k : J) :
    mixed (gram (intBits B) (fun r => intCol (s r))) i j k k =
      patch (bits B)⁻¹ (s i) (s j) (s k) := by
  rw [gram,pair_mixed,pair,realVec_sub,realVec_sub,real_intCol,real_intCol,real_intCol,
    ← inner_bits]
  rfl

theorem gram_cost [Finite J] [Nonempty J] (hz : Zone n l u) (hb : Cloud u l B)
    (hi : Function.Injective s) (hx : ∀ i, energy (solveCol B (s i)) ≤ (n:ℝ)^2)
    (hg : g ≤ limit n u) (hd : #A.det.natAbs.divisors ≤ 2^slots n u 3)
    (hr : Correction R (bits B)⁻¹)
    (hP : ∀ i j k, mixed P i j k k = patch R (s i) (s j) (s k))
    (h1 : Binned (radius n) P Q)
    (h2 : Binned (radius n) Q (gram (intBits B) (fun r => intCol (s r))))
    (hc : ∃ e : J → Code A g, Rectangles e P) :
    totalLog J ≤ 3 * band n u 1 := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨f,hf⟩ := h1
  obtain ⟨a,ha⟩ := h2
  let t (i : J) : Ticket A g n := (e i,f i,a i)
  refine (packing_cost (e := t) hz.base hb hr hi hx ?_ ?_).trans ?_
  · intro i j k hij hik
    rw [← hP]
    exact he i j k k (congrArg Prod.fst hij) (congrArg Prod.fst hik) (congrArg Prod.fst hik)
  · intro i j k hij hik
    obtain ⟨hf₁,ha₁⟩ := Prod.mk.inj (congrArg Prod.snd hij)
    obtain ⟨hf₂,ha₂⟩ := Prod.mk.inj (congrArg Prod.snd hik)
    rw [← hP,← gram_base]
    exact (abs_sub_le _ (mixed Q i j k k) _).trans
      ((add_le_add (hf i j k hf₁ hf₂) (ha i j k ha₁ ha₂)).trans (by norm_num))
  · linarith only [ticket_cost hz hg hd]

end Bernoulli.Reverse
