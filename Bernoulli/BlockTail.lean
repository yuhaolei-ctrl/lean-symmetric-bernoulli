module

public import Bernoulli.DefectCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential decay in dimension times corank on an even-order sample
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Finset

variable {ι : Type} {q m d k n : ℕ} [Fact q.Prime]

def halfFlip (b : ι × ι → Bool) : Sample (ι ⊕ ι) ≃ Sample (ι ⊕ ι) :=
  maskEquiv fun i j => match i,j with
  | inl a,inr c => b (a,c)
  | _,_ => false

def halfRead (A : Sample (ι ⊕ ι)) : (ι × ι → Bool) ≃ (ι × ι → Bool) :=
  xorWord fun p => A s(inl p.1,inr p.2)

def fixedBlocks (q : ℕ) [Fact q.Prime] (A : Sample (ι ⊕ ι)) : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q) :=
  fromBlocks ((binary _ A).submatrix inl inl) 0 0 ((binary _ A).submatrix inr inr)

theorem halfFlip_matrix (A : Sample (ι ⊕ ι)) (b : ι × ι → Bool) :
    binary (ZMod q) (halfFlip b A) =
      offBlock (fieldBit ∘ halfRead A b) + fixedBlocks q A := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [halfFlip,mask_apply,offBlock,fixedBlocks]
  · simp [halfFlip,mask_apply,offBlock,fixedBlocks]
    rfl
  · rw [binary_symm]
    simp [halfFlip,mask_apply,offBlock,fixedBlocks]
    rfl
  · simp [halfFlip,mask_apply,offBlock,fixedBlocks]

variable [Fintype ι] [DecidableEq ι]

theorem mod_block_tail (h : FieldRange q m) (hlo : 40000*(m*d) ≤ Fintype.card ι)
    (hhi : Fintype.card ι ≤ m*k) (hd : 0 < d) (hk : 100*d ≤ k)
    (T : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q)) :
    prob (fun A => k ≤ defect (binary (ZMod q) A + T)) ≤ (1/2:ℝ)^(4*Fintype.card ι*d) := by
  apply prob_randomize_le _ halfFlip
  intro A
  refine le_trans ?_ (offBlock_tail h hlo hhi hd hk (fixedBlocks q A + T))
  exact (prob_equiv (halfRead A) (fun b => by rw [halfFlip_matrix,add_assoc])).le

theorem block_parameters (hmin : 100000 ≤ k) (hmax : k ≤ 2*n) :
    0 < 2*n/k ∧ 0 < k/100000 ∧ 40000*(2*n/k * (k/100000)) ≤ n ∧
    n ≤ 2*n/k*k ∧ 100*(k/100000) ≤ k := by
  have hk : 0 < k := by omega
  have hm : 0 < 2*n/k := Nat.div_pos hmax hk
  have h1 := Nat.div_mul_le_self (2*n) k
  have h2 := Nat.div_mul_le_self k 100000
  refine ⟨hm,by omega,?_,?_,by omega⟩
  · have h := Nat.mul_le_mul_left (2*n/k) h2
    rw [← mul_assoc] at h
    omega
  · have h := Nat.mod_add_div (2*n) k
    rw [mul_comm k] at h
    have h3 := Nat.mod_lt (2*n) hk
    have h4 : k ≤ 2*n/k*k := Nat.le_mul_of_pos_left _ hm
    omega

theorem mod_block_large (h : FieldRange q (2*Fintype.card ι/k)) (hmin : 100000 ≤ k)
    (hmax : k ≤ 2*Fintype.card ι) (T : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod q)) :
    prob (fun A => k ≤ defect (binary (ZMod q) A + T)) ≤
      (1/2:ℝ)^(4*Fintype.card ι*(k/100000)) := by
  obtain ⟨_,hd,hlo,hhi,hk⟩ := block_parameters hmin hmax
  exact mod_block_tail h hlo hhi hd hk T

end Bernoulli
