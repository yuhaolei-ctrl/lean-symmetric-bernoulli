module

public import Bernoulli.LazyColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear tests on bits are dominated by lazy zero tests

The systems may be rectangular, and the right hand side is arbitrary.
Every bit participates in the entire system simultaneously.
-/

@[expose] public section

namespace Bernoulli

open Finset ZMod

variable {q : ℕ} [NeZero q] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

def fieldBit (b : Bool) : ZMod q := if b then 1 else 0

theorem bit_multiplier (x : ZMod q) :
    ‖cmean (fun b : Bool => stdAddChar (x * fieldBit b))‖ ≤ fast x := by
  have he : cmean (fun b : Bool => stdAddChar (x * fieldBit b)) =
      (stdAddChar x + 1) / 2 := by simp [cmean,fieldBit]
  rw [he,norm_div,Complex.norm_ofNat]
  apply le_of_sq_le_sq _ (fast_range x).1
  rw [div_pow,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,add_zero,fast,multiplier]
  nlinarith only [char_pyth x,sq_nonneg (1 - (stdAddChar x).re)]

theorem bit_transform (y : ι → ZMod q) :
    ‖cmean (fun b : ι → Bool => stdAddChar (∑ i, y i * fieldBit (b i)))‖ ≤
      ∏ i, fast (y i) := by
  simp_rw [char_sum]
  rw [cmean_pi (fun i b => stdAddChar (y i * fieldBit b))]
  exact (Finset.norm_prod_le _ _).trans
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => bit_multiplier _))

theorem linear_domination (T : (ι → ZMod q) → κ → ZMod q)
    (C : (κ → ZMod q) → ι → ZMod q)
    (hp : ∀ v z, v ⬝ᵥ T z = ∑ i, C v i * z i) (a : κ → ZMod q) :
    prob (fun b : ι → Bool => T (fieldBit ∘ b) = a) ≤
      prob (fun u : ι → Coin 4 => T (lazyColumn u) = 0) := by
  let f := fun (b : ι → Bool) v => (stdAddChar (v ⬝ᵥ (T (fieldBit ∘ b) - a))).re
  let g := fun (u : ι → Coin 4) v => (stdAddChar (v ⬝ᵥ T (lazyColumn u))).re
  have hf (b : ι → Bool) : ind (T (fieldBit ∘ b) = a) = mean (f b) := by
    unfold f
    rw [vector_char_mean_re,sub_eq_zero]
  have hg (u : ι → Coin 4) : ind (T (lazyColumn u) = 0) = mean (g u) := by
    exact (vector_char_mean_re _).symm
  rw [prob_eq_mean,prob_eq_mean]
  simp_rw [hf,hg]
  rw [mean_comm f,mean_comm g]
  apply mean_mono
  intro v
  let c := stdAddChar (-(v ⬝ᵥ a))
  let F := fun b : ι → Bool => stdAddChar (∑ i, C v i * fieldBit (b i))
  let G := fun u : ι → Coin 4 => stdAddChar (∑ i, C v i * lazyStep (u i))
  have hF (b : ι → Bool) : f b v = (c * F b).re := by
    unfold f c F
    rw [dotProduct_sub,hp,sub_eq_add_neg,add_comm,AddChar.map_add_eq_mul]
    rfl
  have hG (u : ι → Coin 4) : g u v = (G u).re := by
    unfold g G
    rw [hp]
    rfl
  simp_rw [hF,hG]
  rw [← cmean_re (fun b => c * F b),← cmean_re G,cmean_mul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,show ‖c‖ = 1 from char_norm _,one_mul]
  unfold G
  rw [column_transform,Complex.ofReal_re]
  simpa only [fast,Nat.cast_ofNat] using bit_transform (C v)

end Bernoulli
