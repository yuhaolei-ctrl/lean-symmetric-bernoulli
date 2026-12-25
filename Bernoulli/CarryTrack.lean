module

public import Bernoulli.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoding a modular null vector from its binary carries
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

def track (m : ℕ) (x : I → ZMod q) : Fin m → I → ℤ :=
  fun j i => carry ((2^j.val : ℕ) • x i)

omit [Fintype I] in
theorem track_separation {x y : I → ZMod q} {m : ℕ} (h : track m x = track m y)
    (i : I) :
    2^m * |(x i).valMinAbs - (y i).valMinAbs| ≤ (q:ℤ) := by
  have hh (k : ℕ) (hk : k ≤ m) :
      ((2^k:ℕ) • x i).valMinAbs - ((2^k:ℕ) • y i).valMinAbs =
        2^k * ((x i).valMinAbs - (y i).valMinAbs) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := congrFun (congrFun h ⟨k,hk⟩) i
      simp only [track,carry] at he
      rw [pow_succ,pow_succ,show (2:ℕ)^k * 2 = 2^k + 2^k by omega,
        add_smul,add_smul, mul_right_comm,← ih (by omega)]
      omega
  have ht := congrArg abs (hh m le_rfl)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^m)] at ht
  rw [← ht,abs_le]
  have := centered ((2^m:ℕ) • x i)
  have := centered ((2^m:ℕ) • y i)
  omega

variable [DecidableEq I]

theorem decode {B : Sample I} {m : ℕ} (hm : Fintype.card I < 2^m)
    (hB : ¬BitSingular B) {x y : I → ZMod q} (hx : binary (ZMod q) B *ᵥ x = 0)
    (hy : binary (ZMod q) B *ᵥ y = 0) (he : track m x = track m y) : x = y := by
  let z := fun i => (x i).valMinAbs - (y i).valMinAbs
  have hq := NeZero.pos q
  have hv : intBits B *ᵥ z = 0 := by
    have hz : (Int.castRingHom (ZMod q)) ∘ z = x-y := by ext i; simp [z]
    have hc : (intBits B).map (Int.castRingHom (ZMod q)) = binary (ZMod q) B := by
      ext i j
      cases h : B s(i,j) <;> simp [intBits,binary,h]
    have ht : (Int.castRingHom (ZMod q)) ∘ (intBits B *ᵥ z) = 0 := by
      funext i
      rw [Function.comp_apply,RingHom.map_mulVec,hz,hc,mulVec_sub,hx,hy,sub_self]
    funext i
    refine Int.eq_zero_of_abs_lt_dvd ((intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun ht i)) ?_
    apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ 2^m by positivity)
    calc
      _ ≤ (2:ℤ)^m * (∑ j, |intBits B i j * z j|) := mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ _j : I, (q:ℤ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        have ht : (2:ℤ)^m * |z j| ≤ q := track_separation he j
        cases h : B s(i,j) <;> simp [intBits,h,ht]
      _ < (2:ℤ)^m * (q:ℤ) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (by positivity)
  have hne : (intBits B).det ≠ 0 := by
    intro h
    apply hB
    rw [BitSingular,← cast_det,h,Int.cast_zero]
  have h0 : z = 0 := Parity.int_injective hne (by rw [hv,mulVec_zero])
  ext i
  have hh : (x i).valMinAbs = (y i).valMinAbs := sub_eq_zero.mp (congrFun h0 i)
  exact (coe_valMinAbs (x i)).symm.trans ((congrArg (fun s : ℤ => (s : ZMod q)) hh).trans
    (coe_valMinAbs _))

end Bernoulli.Spectrum
