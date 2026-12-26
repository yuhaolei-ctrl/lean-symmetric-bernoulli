module

public import Bernoulli.SliceTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous decay test for one more symmetric row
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

def Regular (A : Matrix I I (ZMod q)) (J : Finset I) (δ : ℝ) :=
  ∀ t : ZMod q, ∀ a d : J → Bool, ∀ v ≠ 0, A *ᵥ v = t • wordDiff (ZMod q) J a d →
    ‖fan (Jᶜ) v‖ ≤ δ

omit [Fintype I] [NeZero q] in
theorem neq_shift {a d : J → Bool} (ha : a ≠ d) {t : ZMod q} (ht : t ≠ 0) :
    t • wordDiff (ZMod q) J a d ≠ 0 := by
  intro he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hh := congrFun he i.val
  simp only [wordDiff,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,wordVec_apply,join_apply,
    dite_eq_left i.property,Subtype.coe_eta,Pi.zero_apply] at hh
  cases ea : a i <;> cases ed : d i <;> simp [ea,ed,ht] at hi hh

theorem Regular.decays (h : Regular A J δ) (hr : 2*r ≠ 0) (c : Vec I q) :
    Decays A J r c (fun _ => 1) δ := by
  intro a d ha v hv
  have hn : v ≠ 0 := by
    intro he
    rw [he,mulVec_zero] at hv
    exact neq_shift ha (by rw [neg_mul]; exact neg_ne_zero.mpr hr) hv.symm
  simp only [contrast,map_one,mul_one,mod_slice]
  exact h _ a d v hn hv

theorem char_bits (v : Vec I q) :
    cmean (fun x => stdAddChar (v ⬝ᵥ wordVec (ZMod q) x)) = fan univ v := by
  simp only [dotProduct_comm v,word_dot,walk,char_sum]
  rw [cmean_pi (fun i b => stdAddChar (pick (v i) b))]
  exact prod_congr rfl fun i _ => by simp [cmean,Cube.half,add_comm]

theorem Regular.col (h : Regular A J δ) (c : Vec I q) {v : Vec I q} (hv : A *ᵥ v = 0)
    (hd : 0 ≤ δ) :
    ‖cmean (fun x => stdAddChar (v ⬝ᵥ column c x) * 1)‖ ≤ δ + ind (v = 0)*1 := by
  by_cases hn : v = 0
  · simp [hn,hd]
  have he := h 0 (fun _ => false) (fun _ => false) v hn (by rw [zero_smul,hv])
  simp only [column,dotProduct_add,AddChar.map_add_eq_mul,mul_one,cmean_mul,char_bits,norm_mul,
    char_norm,one_mul,ind_of_false hn,add_zero]
  exact (fan_sub (subset_univ _) _).trans he

namespace Test

theorem unweighted (T : Test A) (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K)
    (hδ : 0 ≤ δ) (h : Regular A J δ) (c : Vec I q) :
    ‖cmean (fun x => T.mode 0 (column c x))‖ ≤ (K*δ+1)*T.mass := by
  simpa only [mul_one] using T.zero_law.average hs hK T.mode_mass.le (column c) (fun _ => 1)
    hδ zero_le_one (fun v hv => h.col c hv hδ)

end Test

end Bernoulli.Orbit
