module

public import Bernoulli.MomentChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of the size of modular kernels by one profile
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

open Real

variable {l u : ℕ} {B : Sample I}

theorem fiber_card (q : ℕ) [NeZero q] (B : Sample I) :
    #(Orbit.fiber (binary (ZMod q) B) 0) = Nat.card (nullGroup q B) := by
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun v => mem_fiber)

theorem to_full (t : ℕ) [NeZero t] (q : ℕ) [NeZero q] (hb : ¬BitSingular B)
    (ht : (intBits B).det.natAbs ∣ t) :
    Nat.card (nullGroup q B) ≤ num (nullGroup t B) q := by
  choose f hf using fun x : nullGroup q B => bridge_surjective hb ht (bridge q B x)
  have hx (x : nullGroup q B) : q • f x = 0 := by
    apply bridge_injective hb
    rw [map_nsmul,hf,← map_nsmul,show q • x = (0 : nullGroup q B) from
      Subtype.ext (killed _),map_zero,map_zero]
  let g : nullGroup q B → cut (nullGroup t B) q :=
    fun x => ⟨(f x).val,(f x).property,congrArg Subtype.val (hx x)⟩
  apply Nat.card_le_card_of_injective g
  intro x y he
  have h : f x = f y := Subtype.ext (congrArg (fun z : cut (nullGroup t B) q => z.val) he)
  exact bridge_injective hb ((hf x).symm.trans ((congrArg _ h).trans (hf y)))

theorem fiber_log (t : ℕ) [NeZero t] (q : ℕ) [NeZero q] (hb : ¬BitSingular B)
    (ht : (intBits B).det.natAbs ∣ t) :
    log (#(Orbit.fiber (binary (ZMod q) B) 0):ℝ) ≤ log (q:ℝ) + W (nullGroup t B) 1 := by
  rw [fiber_card]
  have he := Real.log_le_log (by exact_mod_cast (Nat.card_pos : 0 < Nat.card (nullGroup q B)))
    (Nat.cast_le.mpr (to_full t q hb ht))
  have hp := Profile.lower (nullGroup t B) 1 (NeZero.pos q)
  rw [score,Nat.cast_one,one_mul] at hp
  linarith only [he,hp]

theorem fiber_small {B : Sample (Fin n)} (q : ℕ) [NeZero q] (hb : ¬BitSingular B)
    (hq : q^4 ≤ 2^k) (hw : W (nullGroup (full n) B) 1 ≤ (k:ℝ)/4) :
    #(Orbit.fiber (binary (ZMod q) B) 0) ≤ 2^k := by
  have he := fiber_log _ q hb (covers hb)
  have hq' := NeZero.pos q
  have hl := Real.log_le_log (by positivity : 0 < (q:ℝ)^4)
    (by exact_mod_cast hq : (q:ℝ)^4 ≤ 2^k)
  rw [log_pow,log_pow,Nat.cast_ofNat] at hl
  have hs : 0 < (#(Orbit.fiber (binary (ZMod q) B) 0):ℝ) := by
    rw [fiber_card]
    exact Nat.cast_pos.mpr Nat.card_pos
  suffices (#(Orbit.fiber (binary (ZMod q) B) 0):ℝ) ≤ 2^k by exact_mod_cast this
  rw [← Real.log_le_log_iff hs (by positivity),log_pow]
  linarith only [he,hl,hw,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]

end Bernoulli.Frame
