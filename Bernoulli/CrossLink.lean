module

public import Bernoulli.LinkPair
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two alternatives in the conditional quadratic test
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Matrix Parity

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]
  {A : Sample I} {v : I → ZMod q} {x y : I → ℤ}

omit [Fintype I] [DecidableEq I] [NeZero q] in
theorem reduce_nsmul (x : I → ℤ) (n : ℕ) :
    reduceVec q (n • x) = n • reduceVec q x := by
  funext i
  simp [reduceVec,nsmul_eq_mul]

omit [DecidableEq I] in
theorem order_scale (v : I → ZMod q) (k : ℕ) (hk : 0 < k) :
    log (addOrderOf v) ≤ log k + log (addOrderOf (k • v)) := by
  have he : addOrderOf v ∣ addOrderOf (k • v) * k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,mul_smul,addOrderOf_nsmul_eq_zero]
  have h1 := addOrderOf_pos (k • v)
  rw [← log_mul (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr h1.ne'),
    ← Nat.cast_mul,mul_comm k]
  exact log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos h1 hk) he))

theorem kill_word {z : I → ZMod q} (hv : v ∈ nullGroup q A) (hz : z ∈ nullGroup q A)
    {a b : I → Bool} (h : Links A z ((2:ℤ) • (intCol a - intCol b))) :
    walk ((addOrderOf z * 2) • v) univ a = walk ((addOrderOf z * 2) • v) univ b := by
  have he := annihilator (linked_multiple hz h) hv
  have hh : (2:ℤ) • (intCol a - intCol b) = (2:ℕ) • (intCol a - intCol b) := by
    rw [two_zsmul,two_smul]
  rw [hh,← mul_smul,reduce_nsmul,reduce_sub,reduce_word,reduce_word,
    smul_dotProduct,← dotProduct_smul,sub_dotProduct,word_dot,word_dot] at he
  exact sub_eq_zero.mp he

def base (S : Finset I) (y : S → Bool) := joinBits S (fun _ => false,y)

omit [Fintype I] in
theorem shift_word {S : Finset I} (a b : S → Bool) (x : RestBits S) :
    intCol (joinBits S (x,a)) - intCol (joinBits S (x,b)) =
      intCol (base S a) - intCol (base S b) :=
  wordDiff_eq S x a b (K := ℤ)

omit [NeZero q] in
theorem twice_word (hA : ¬BitSingular A) {S : Finset I} {a b : S → Bool}
    (h : Links A v ((2:ℤ) • (intCol (base S a) - intCol (base S b))))
    {x y : RestBits S}
    (hxa : Branch A (joinBits S (x,a))) (hxb : Branch A (joinBits S (x,b)))
    (hya : Branch A (joinBits S (y,a))) (hyb : Branch A (joinBits S (y,b))) :
    wordVec (ZMod q) (joinBits S (x,a)) ⬝ᵥ v =
      wordVec (ZMod q) (joinBits S (y,a)) ⬝ᵥ v := by
  have hx (z : I → Bool) (hz : Branch A z) : Whole (dualPair A (intCol z) (intCol z)) := by
    rw [dual_self]
    exact hz.2.2
  have hh := two_form A _ _ _ _ ((shift_word a b x).trans (shift_word a b y).symm)
    (hx _ hxa) (hx _ hxb) (hx _ hya) (hx _ hyb)
  rw [shift_word] at hh
  have ht := whole_link hA h hh
  rw [reduce_sub,reduce_word,reduce_word,sub_dotProduct] at ht
  exact sub_eq_zero.mp ht

end Bernoulli.Profile
