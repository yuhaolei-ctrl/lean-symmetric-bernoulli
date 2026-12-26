module

public import Bernoulli.Express
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long separated families for every relevant integer multiplier
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

theorem close_charge (w : Scale n l u) (h : Close u U V) {s : ℕ}
    (hs : (s:ℝ)*u^2 ≤ n) :
    logSq (U ⊓ V) +
      ((finrank ℤ U:ℝ) - finrank ℤ (U ⊓ V : Parity.Grid (Fin n)) + s) * (10^17 * l)
      ≤ height n l u := by
  have ht := w.up
  let d := (finrank ℤ U:ℝ) - finrank ℤ (U ⊓ V : Parity.Grid (Fin n))
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left))
  have h1 : d*(u:ℝ)^2 ≤ 500*n := by
    have he := pow_le_pow_right₀ w.window.u_real (by decide : (2:ℕ) ≤ 5)
    exact (mul_le_mul_of_nonneg_left he hd).trans h.loss
  have h2 : (d+s) * (10^20*u) ≤ (n:ℝ) := by
    have hi := mul_le_mul_of_nonneg_right w.hu (by positivity : 0 ≤ (d+s) * (u:ℝ))
    linarith only [hi,h1,hs,Nat.cast_nonneg (α := ℝ) n]
  have h3 : 10*(u:ℝ)^7 ≤ l := by
    have hi := mul_le_mul_of_nonneg_right w.hu (by positivity : 0 ≤ (u:ℝ)^7)
    linarith only [hi,w.pow (a := 8) (by decide),w.hl]
  rw [height,le_div_iff₀ (by positivity)]
  change (logSq (U ⊓ V) + (d+s)*_) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right h.meet (Nat.cast_nonneg (α := ℝ) u),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) l),
    show (0:ℝ) ≤ n * (l:ℝ) by positivity]

omit [NeZero q] in
theorem abs_order (v : Fin n → ZMod q) (p : ℤ) :
    addOrderOf (p.natAbs • v) = addOrderOf (p • v) := by
  rw [← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 p with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_smul,addOrderOf_neg]

theorem long_apart (w : Scale n l u) {A : Sample (Fin n)} (hA : ¬BitSingular A)
    (hv : v ∈ Profile.nullGroup q A) (hl : height n l u ≤ log (addOrderOf v))
    (h : Cover u v U) (hu : Separated U)
    {p : ℤ} (hp : |p| ≤ (Freq l:ℤ)) (hp' : p ≠ 0) :
    ∃ S, Apart v U l p S ∧ (n:ℝ) ≤ (#S:ℝ)*u^2 := by
  obtain ⟨S,hs,he⟩ := maximal_apart v U l p
  refine ⟨S,hs,?_⟩
  by_contra! hh
  obtain ⟨V,hk,hc⟩ := h.approx
  have ht := (representation_cost w hA hv hp he hu hk).trans (close_charge w hc hh.le)
  have hz := Profile.order_scale v p.natAbs (Int.natAbs_pos.mpr hp')
  rw [abs_order] at hz
  have h0 : (p.natAbs:ℤ) ≤ Freq l := by rwa [Int.natCast_natAbs]
  have h1 := log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hp'))
    (Nat.cast_le.mpr (Int.ofNat_le.mp h0))
  linarith only [ht,hl,hz,h1,freq_log l,w.height_lower,w.hl]

theorem plane_separated {s : Seed n u} : Separated (plane s) :=
  (minimum_spec _ (show 0 < level u from Nat.two_pow_pos _)).2.1

end Bernoulli.Cube
