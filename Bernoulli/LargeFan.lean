module

public import Bernoulli.CenteredLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform decay of binary Fourier coefficients for shifted solutions
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

open Cube

variable [NeZero q] {r : ℝ}

omit [DecidableEq I] [NeZero q] in
theorem cast_apply (A : Sample I) (v : I → ℤ) (i : I) :
    ((intBits A *ᵥ v) i : ZMod q) =
      (binary (ZMod q) A *ᵥ (fun j => (v j : ZMod q))) i := by
  rw [binary_mulVec,show intBits A = binary ℤ A from rfl,binary_mulVec,walk,walk,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  cases row i A j <;> simp

omit [DecidableEq I] [NeZero q] in
theorem congruent {T : Matrix I I (ZMod q)} {z : I → ZMod q}
    {v : I → ℤ} {A B : Sample I}
    (ha : (binary (ZMod q) A + T) *ᵥ (fun j => (v j:ZMod q)) = z)
    (hb : (binary (ZMod q) B + T) *ᵥ (fun j => (v j:ZMod q)) = z)
    (i : I) : (q:ℤ) ∣ (intBits A *ᵥ v) i - (intBits B *ᵥ v) i := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,cast_apply,cast_apply]
  rw [add_mulVec] at ha hb
  exact congrFun (add_right_cancel (hb.trans ha.symm)) _

def Tiny (T : Matrix I I (ZMod q)) (z : I → ZMod q) (r : ℝ)
    (v : I → ℤ) (B : Sample I) :=
  Bounded B ∧ (binary (ZMod q) B + T) *ᵥ (fun i => (v i:ZMod q)) = z ∧
    energy (realVec v) ≤ (q:ℝ)^2 * (10*r)

theorem tiny_prob (w : Range (Fintype.card I) l u m) (hr : 40000*r ≤ (mesh l u:ℝ)^2)
    (T : Matrix I I (ZMod q)) (z : I → ZMod q) :
    prob (fun A => ∃ v, Eligible u m v ∧ Tiny T z r v A) ≤ (1/2:ℝ)^(60*Fintype.card I) := by
  refine dense_inputs w (NeZero.pos q) (Tiny T z r)
    (fun _ _ _ ha hb => congruent ha.2.1 hb.2.1) ?_
  intro v A B ha hb
  refine (sub_energy ha.1 hb.1 _).trans ?_
  rw [Nat.cast_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left ha.2.2 (by positivity)).trans ?_
  calc
    _ = (q:ℝ)^2 * (40000*r) * (10*Fintype.card I) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
      (by positivity)

def LargeFan (T : Matrix I I (ZMod q)) (z : I → ZMod q) (J : Finset I)
    (r : ℝ) (A : Sample I) :=
  ∃ v ≠ 0, (binary (ZMod q) A + T) *ᵥ v = z ∧ exp (-r) ≤ ‖fan (Jᶜ) v‖

theorem large_split (w : Range (Fintype.card I) l u m) (hq : q ≤ 2^m)
    {T : Matrix I I (ZMod q)} {z : I → ZMod q} {J : Finset I} (hj : (#J:ℝ) ≤ r)
    {A : Sample I} (h : LargeFan T z J r A) :
    ¬Bounded A ∨ Sparse T z A ∨ ∃ v, Eligible u m v ∧ Tiny T z r v A := by
  by_cases ha : Bounded A
  · right
    obtain ⟨x,hx,he,hf⟩ := h
    rcases le_or_gt #(active x) (Fintype.card I / 128) with hs|hs
    · exact Or.inl ⟨x,hx,he,hs⟩
    have hz := short_arc J (Cube.lift ∘ x) hj (by rw [swing_lift]; exact hf)
    right
    refine ⟨centered ∘ x,eligible_of_large w (x := x)
      (fun i => (centered_abs _).trans (by exact_mod_cast hq))
      (fun _ => cast_centered _) hs,ha,?_,?_⟩
    · simpa only [Function.comp_apply,cast_centered] using he
    · rw [centered_vec,energy_smul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
  exact Or.inl ha

end Bernoulli.Arc
