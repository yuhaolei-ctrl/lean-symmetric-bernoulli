module

public import Bernoulli.MaskChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Return probabilities for a sparse signed sum
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D : Type} [Fintype D] [DecidableEq D]
variable [DecidableEq I] {d : ℕ} [NeZero d]

def signStep (u : Coin d) : ℤ :=
  if u.1 = 0 then (if u.2 then 1 else -1) else 0

theorem sign_bound (u : Coin d) : |signStep u| ≤ 1 := by
  unfold signStep
  split_ifs <;> simp

def word (S : Finset I) (b : I → Coin d) : I → ℤ :=
  fun i => if i ∈ S then signStep (b i) else 0

def evalVec (v : I → D → ZMod q) (w : I → ℤ) : D → ZMod q := ∑ i, w i • v i

omit [DecidableEq D] [NeZero q] in
theorem dot_word (v : I → D → ZMod q) (u : D → ZMod q) (S : Finset I)
    (b : I → Coin d) :
    u ⬝ᵥ evalVec v (word S b) = ∑ i, mask S (freq v u) i * lazyStep (b i) := by
  rw [evalVec,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  have he : ((signStep (b i):ℤ):ZMod q) = lazyStep (b i) := by
    unfold signStep lazyStep
    split_ifs <;> simp
  by_cases h : i ∈ S
  · simp only [word,mask,h,ite_true,freq_apply]
    rw [dotProduct_smul,zsmul_eq_mul,he,mul_comm]
  · simp [word,mask,h]

noncomputable def chance (d : ℕ) [NeZero d] (v : I → D → ZMod q) (S : Finset I)
    (a : D → ZMod q) := atom (fun b : I → Coin d => evalVec v (word S b)) a

noncomputable def wave (d : ℕ) (v : I → D → ZMod q) (S : Finset I) (u : D → ZMod q) :=
  ∏ i, multiplier (1/(d:ℝ)) (mask S (freq v u) i)

theorem chance_formula (v : I → D → ZMod q) (S : Finset I) (a : D → ZMod q) :
    chance d v S a = mean (fun u => (stdAddChar (u ⬝ᵥ a)).re * wave d v S u) := by
  let f := fun (b : I → Coin d) u => (stdAddChar (u ⬝ᵥ (evalVec v (word S b) - a))).re
  have hf (b : I → Coin d) : ind (evalVec v (word S b) = a) = mean (f b) := by
    unfold f
    rw [vector_char_mean_re,sub_eq_zero]
  rw [chance,atom,prob_eq_mean]
  simp_rw [hf]
  rw [mean_comm f]
  congr 1
  funext u
  let y := mask S (freq v u)
  let c := stdAddChar (-(u ⬝ᵥ a))
  let F := fun b : I → Coin d => stdAddChar (∑ i, y i * lazyStep (b i))
  have hF (b : I → Coin d) : f b u = (c * F b).re := by
    unfold f c F
    rw [dotProduct_sub,dot_word,sub_eq_add_neg,add_comm,AddChar.map_add_eq_mul]
  simp_rw [hF]
  rw [← cmean_re (fun b => c * F b),cmean_mul]
  unfold F
  rw [column_transform, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  unfold c
  rw [char_neg_conj,Complex.conj_re]
  rfl

theorem return_formula (v : I → D → ZMod q) (S : Finset I) :
    chance d v S 0 = mean (wave d v S) := by simp [chance_formula]

omit [DecidableEq D] [NeZero d] in
theorem wave_insert (v : I → D → ZMod q) {S : Finset I} {i : I} (hi : i ∉ S) (u : D → ZMod q) :
    wave d v (insert i S) u = multiplier (1/(d:ℝ)) (u ⬝ᵥ v i) * wave d v S u := by
  have h (T : Finset I) : wave d v T u = ∏ j ∈ T, multiplier (1/(d:ℝ)) (u ⬝ᵥ v j) := by
    rw [wave,← prod_filter_of_ne (s := univ) (p := fun j => j ∈ T) (by
      intro j _ hx
      by_contra hh
      simp [mask,hh,multiplier] at hx),filter_mem_eq_inter,univ_inter]
    exact prod_congr rfl fun j hj => by simp [mask,hj]
  rw [h,h,prod_insert hi]

end Bernoulli.Spectrum
