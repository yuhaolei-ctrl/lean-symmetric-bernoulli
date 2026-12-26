module

public import Bernoulli.KernelPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the Fourier condition for every required modulus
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

def Irregular (B : Sample I) (T : Mat I) (J : Finset I) (k q : ℕ) :=
  ∃ _ : NeZero q, ¬Orbit.Regular (binary (ZMod q) B + T.map (Int.castRingHom (ZMod q)))
    J (slack k)

theorem regular_all [Nonempty I] (w : Orbit.Size (Fintype.card I) l u k) (hM : M^2 ≤ 2^k)
    {J : Finset I} (hJ : #J = 16*k) (T : Mat I) :
    prob (fun B => ∃ q ∈ Icc 1 (M^2), Irregular B T J k q) ≤
      (1/2:ℝ)^(Fintype.card I/16) := by
  have hu (q : ℕ) (hq : q ∈ Icc 1 (M^2)) :
      prob (fun B => Irregular B T J k q) ≤ (1/2:ℝ)^(Fintype.card I/8) := by
    let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    exact (prob_mono fun _ h => h.choose_spec).trans
      (Orbit.regular_tail w ((mem_Icc.mp hq).2.trans hM) hJ (T.map (Int.castRingHom (ZMod q))))
  refine (prob_union_le (Icc 1 (M^2)) (fun q B => Irregular B T J k q) _ hu).trans ?_
  have hc : #(Icc 1 (M^2)) ≤ 2^k := by simpa using hM
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
    (#(Icc 1 (M^2)):ℝ) ≤ 2^k) (by positivity)).trans ?_
  rw [_root_.one_div_pow,_root_.one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := w.gap; omega)

theorem eligible_of_good {B : Sample (Fin n)} (hb : ¬ BitSingular B)
    (hw : W (nullGroup (full n) B) 1 ≤ (k:ℝ)/4) (hk : 0 < k) (hm : M^8 ≤ 2^k)
    {J : Finset (Fin n)} (hJ : #J = 16*k)
    (hreg : ¬∃ q ∈ Icc 1 (M^2), Irregular B 0 J k q) :
    Eligible (intBits B) M k := by
  have h1 : M^2 ≤ 2^k := by
    by_cases h : M = 0
    · simp [h]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 2 ≤ 8)).trans hm
  refine ⟨hk,h1,J,hJ,?_⟩
  intro q inst hq
  have hc : (intBits B).map (Int.castRingHom (ZMod q)) = binary (ZMod q) B := cast_binary B
  rw [hc]
  have hl : q^4 ≤ 2^k := (Nat.pow_le_pow_left hq 4).trans (by rw [← pow_mul]; exact hm)
  refine ⟨?_,fiber_small q hb hl hw,?_⟩
  · ext i j
    exact binary_symm B j i
  by_contra h
  apply hreg
  refine ⟨q,mem_Icc.mpr ⟨NeZero.pos q,hq⟩,inst,?_⟩
  have h0 : (0 : Mat (Fin n)).map (Int.castRingHom (ZMod q)) = 0 := by ext; simp
  rwa [h0,add_zero]

end Bernoulli.Frame
