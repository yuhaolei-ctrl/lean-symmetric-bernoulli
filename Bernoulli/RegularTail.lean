module

public import Bernoulli.OrbitBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous control of all modular frequencies from the resampled block
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

variable {A : Matrix I I (ZMod q)} {b : Vec I q} {g : Vec I q → ℂ}
variable {K M δ : ℝ}

open Arc

variable {J : Finset I} {r : ZMod q} {c : Vec I q} {P : (I → Bool) → ℂ}

variable {k n l u m : ℕ}

structure Size (n l u k : ℕ) : Prop where
  range : Arc.Range n l u k
  gap : 1000*k ≤ n
  mesh : 640000*k ≤ Arc.mesh l u ^ 2

theorem slack_lower (k : ℕ) : exp (-(16*k:ℝ)) ≤ slack k := by
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have ht := pow_le_pow_left₀ (exp_pos _).le he (16*k)
  rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_neg_one] at ht
  exact ht

theorem Size.remaining (w : Size n l u k) :
    (2:ℝ)^(33*k) * (1/2)^(n/4) ≤ (1/2)^(n/8) := by
  rw [_root_.one_div_pow,_root_.one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := w.gap
  omega

theorem regular_tail [Nonempty I] (w : Size (Fintype.card I) l u k) (hq : q ≤ 2^k)
    (hj : #J = 16*k) (T : Matrix I I (ZMod q)) :
    prob (fun B => ¬Regular (binary (ZMod q) B + T) J (slack k)) ≤
      (1/2:ℝ)^(Fintype.card I/8) := by
  classical
  let P := fun a : ZMod q × (J → Bool) × (J → Bool) => LargeFan T (a.1 • wordDiff (ZMod q) J a.2.1 a.2.2) J (16*k)
  have hr : 40000 * (16*(k:ℝ)) ≤ (mesh l u:ℝ)^2 := by
    rw [← mul_assoc,show (40000:ℝ)*16=640000 by norm_num]
    exact_mod_cast w.mesh
  have hp (a : ZMod q × (J → Bool) × (J → Bool)) (_ : a ∈ univ) : prob (P a) ≤ (1/2:ℝ)^(Fintype.card I/4) :=
    fan_tail w.range hq hr T _ J (by rw [hj,Nat.cast_mul,Nat.cast_ofNat])
  refine (prob_mono ?_).trans ((prob_union_le_sum univ P).trans
    ((sum_le_sum hp).trans (le_trans ?_ w.remaining)))
  · intro B hB
    unfold Regular at hB
    push Not at hB
    obtain ⟨t,a,d,v,hv,he,ha⟩ := hB
    exact ⟨(t,a,d),mem_univ _,v,hv,he,(slack_lower _).trans ha.le⟩
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : Fintype.card (ZMod q × (J → Bool) × (J → Bool)) ≤ 2^(33*k) := by
    simp only [Fintype.card_prod,ZMod.card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hj]
    rw [show 33*k = k+(16*k+16*k) by omega,pow_add,pow_add]
    exact Nat.mul_le_mul_right _ hq
  exact_mod_cast ht

end Bernoulli.Orbit
