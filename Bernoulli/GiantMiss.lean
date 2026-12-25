module

public import Bernoulli.GiantAtom
import Mathlib.Tactic.Positivity

/-!
# Testing all large prime divisors on a fresh column

On a nonsingular core, at most n² primes can divide the determinant.
The deterministic atom estimate applies simultaneously to this list,
even though the list depends on the core.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {n q Q k : ℕ}

theorem factor_card {d : ℕ} (hd : d ≠ 0) (hl : d ≤ n.factorial) :
    #d.primeFactors ≤ n^2 := by
  have he : 2^#d.primeFactors ≤ d := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) d.prod_primeFactors_dvd)
    rw [← prod_const]
    exact prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (he.trans (hl.trans (Nat.factorial_le_pow _))).trans ?_
  rw [sq, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Miss (q : ℕ) (B : Sample ι) (x : ι → Bool) : Prop :=
  (binary (ZMod q) B).det = 0 ∧
    ∀ v : ι → ZMod q, binary (ZMod q) B *ᵥ v = 0 → wordVec (ZMod q) x ⬝ᵥ v = 0

def GiantMiss (Q : ℕ) (B : Sample ι) (x : ι → Bool) : Prop :=
  ∃ q : ℕ, Q < q ∧ q.Prime ∧ Miss q B x

theorem miss_bound [Fact q.Prime] {B : Sample ι} (hb : ¬BitSingular B)
    (hq : (Fintype.card ι + 1)^(4*k) < q) :
    prob (Miss q B) ≤ (1/2:ℝ)^k := by
  by_cases hd : (binary (ZMod q) B).det = 0
  · obtain ⟨v,hn,hv⟩ := exists_mulVec_eq_zero_iff.mpr hd
    refine le_trans ?_ (giant_atom hb hq hn hv 0)
    apply prob_mono
    intro x hx
    exact (word_dot v x).symm.trans (hx.2 v hv)
  rw [prob_of_empty fun _ h => hd h.1]
  positivity

theorem prime_divisor [Fact q.Prime] {B : Sample ι} (hb : ¬BitSingular B)
    (hd : (binary (ZMod q) B).det = 0) :
    q ∈ (intBits B).det.natAbs.primeFactors := by
  have h : (q:ℤ) ∣ (intBits B).det := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod q) (intBits B).det = 0
    rwa [RingHom.map_det,cast_binary]
  exact Nat.mem_primeFactors.mpr ⟨Fact.out,Int.natCast_dvd.mp h,
    Int.natAbs_ne_zero.mpr (int_det_ne hb)⟩

theorem giant_miss_bound (hQ : (n+1)^(4*k) ≤ Q) (B : Sample (Fin n)) :
    prob (GiantMiss Q B) ≤ ind (BitSingular B) + (n:ℝ)^2 * (1/2:ℝ)^k := by
  by_cases hb : BitSingular B
  · rw [ind_of_true hb]
    exact (prob_le_one _).trans (le_add_of_nonneg_right (by positivity))
  rw [ind_of_false hb,zero_add]
  let S := (intBits B).det.natAbs.primeFactors
  let P := fun q x => Q < q ∧ Miss q B x
  have h (q : ℕ) (hq : q ∈ S) : prob (P q) ≤ (1/2:ℝ)^k := by
    have : Fact q.Prime := ⟨(Nat.mem_primeFactors.mp hq).1⟩
    by_cases ht : Q < q
    · exact (prob_mono (fun _ h => h.2)).trans
        (miss_bound hb (by rw [Fintype.card_fin]; exact hQ.trans_lt ht))
    rw [prob_of_empty fun _ h => ht h.1]
    positivity
  have hs : (#S:ℝ) ≤ (n:ℝ)^2 :=
    by exact_mod_cast factor_card (Int.natAbs_ne_zero.mpr (int_det_ne hb)) (intBits_det_le B)
  refine le_trans ?_ ((prob_union_le S P _ h).trans
    (mul_le_mul_of_nonneg_right hs (by positivity)))
  apply prob_mono
  rintro x ⟨q,hq,hp,hm⟩
  have : Fact q.Prime := ⟨hp⟩
  exact ⟨q,prime_divisor hb hm.1,hq,hm⟩

end Bernoulli
