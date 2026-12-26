module

public import Bernoulli.BorderModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resampling a border test in the presence of a bounded phase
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

variable {r : ZMod q} {c : Vec I q} {P : (I → Bool) → ℂ} {J : Finset I}

def column (c : Vec I q) (x : I → Bool) := c + wordVec (ZMod q) x

def slice (J : Finset I) (c : Vec I q) (a : J → Bool) (x : RestBits J) :=
  column c (joinBits J (x,a))

def contrast (J : Finset I) (P : (I → Bool) → ℂ) (a d : J → Bool) (x : RestBits J) :=
  P (joinBits J (x,a)) * conj (P (joinBits J (x,d)))

def Decays (A : Matrix I I (ZMod q)) (J : Finset I) (r : ZMod q)
    (c : Vec I q) (P : (I → Bool) → ℂ) (δ : ℝ) :=
  ∀ a d : J → Bool, a ≠ d → ∀ v, A *ᵥ v = (-2*r) • wordDiff (ZMod q) J a d →
    ‖cmean (fun x => stdAddChar (v ⬝ᵥ slice J c d x) * contrast J P a d x)‖ ≤ δ

namespace Test

variable (T : Test A)

noncomputable def block (r : ZMod q) (c : Vec I q) (P : (I → Bool) → ℂ)
    (x : I → Bool) := T.mode r (column c x) * P x

theorem cross_eq (J : Finset I) (r : ZMod q) (c : Vec I q) (P : (I → Bool) → ℂ)
    (a d : J → Bool) (x : RestBits J) :
    T.block r c P (joinBits J (x,a)) * conj (T.block r c P (joinBits J (x,d))) =
      T.diff r (wordDiff (ZMod q) J a d) (slice J c d x) * contrast J P a d x := by
  have he : slice J c d x + wordDiff (ZMod q) J a d = column c (joinBits J (x,a)) := by
    rw [← wordDiff_eq J x a d]
    simp only [slice,column,add_assoc,add_sub_cancel]
  rw [block,block,map_mul,diff,he,contrast,mul_mul_mul_comm]
  rfl

theorem cross (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K) (hδ : 0 ≤ δ)
    (hf : Decays A J r c P δ) (a d : J → Bool) (had : a ≠ d) :
    ‖cmean (fun x => T.block r c P (joinBits J (x,a)) * conj (T.block r c P (joinBits J (x,d))))‖ ≤
      K*δ*(K*T.mass)^2 := by
  simp_rw [T.cross_eq]
  have he := (T.diff_law r (wordDiff (ZMod q) J a d)).average hs hK
    (T.diff_bound hs hK _ _) (slice J c d) (contrast J P a d) hδ le_rfl (η := 0)
    (fun v hv => by rw [mul_zero,add_zero]; exact hf a d had v hv)
  rwa [add_zero] at he

theorem resample (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K) (hδ : 0 ≤ δ)
    (hp : ∀ x, ‖P x‖ ≤ 1) (hf : Decays A J r c P δ) :
    ‖cmean (T.block r c P)‖^2 ≤
      ((1/2:ℝ)^#J + K*δ)*(K*T.mass)^2 := by
  let f := fun x a => T.block r c P (joinBits J (x,a))
  have he : cmean (T.block r c P) = cmean (fun x => cmean (f x)) :=
    (avg_equiv (joinBits J) (f := fun p => f p.1 p.2) (g := T.block r c P)
      (fun _ => rfl)).symm.trans (avg_prod f)
  rw [he]
  have ht : (1/2:ℝ)^#J = prob (fun p : (J → Bool) × (J → Bool) => p.1 = p.2) := by
    rw [prob_diagonal,_root_.one_div_pow]
    simp [Nat.card_eq_fintype_card]
  rw [ht,prob_eq_mean,← mean_const (Ω := (J → Bool) × (J → Bool)) (K*δ),← mean_add,
    ← mean_mul_const]
  refine (decouple f).trans (mean_mono ?_)
  rintro ⟨a,d⟩
  by_cases h : a = d
  · subst d
    have hK' : 0 ≤ K := (Nat.cast_nonneg _).trans hK
    rw [ind_of_true rfl,add_mul,one_mul]
    refine le_add_of_le_of_nonneg (avg_bound ?_) (by positivity)
    intro x
    have hx : ‖f x a‖ ≤ K*T.mass := by
      unfold f
      rw [block,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hp _)).trans (T.max_mode hs hK _ _)
    rw [norm_mul,RCLike.norm_conj,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [ind_of_false h,zero_add]
  exact T.cross hs hK hδ hf a d h

end Test

end Bernoulli.Orbit
