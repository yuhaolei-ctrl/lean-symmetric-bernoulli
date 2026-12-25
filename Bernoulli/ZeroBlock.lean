module

public import Bernoulli.HalfBlock
import Mathlib.Tactic.Linarith

/-!
# Vanishing of all mixed differences on a principal block

At each stage the rank stays bounded and the mixed differences
are divided by two. Strict bounds by powers of two give a uniform
number of iterations.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix

variable {I : Type} [Fintype I] [Nonempty I] {K n : ℕ}

def ZeroOn (M : Matrix I I ℤ) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, mixed M i j k l = 0

theorem zero_block_aux (m b : ℕ) (M : Matrix I I ℤ) (hm : ∀ i j, |M i j| ≤ (K:ℤ))
    (hr : rankOverReal M ≤ n)
    (hk : ∀ i j k l, |mixed M i j k l| ≤ (K:ℤ))
    (hp : ∀ i j k l, |mixed M i j k l| < (2:ℤ)^m) :
    ∃ T : Set I, T.Nonempty ∧ totalLog I ≤ sizeLog T + m * stepCost n K b ∧ ZeroOn M T := by
  classical
  induction m generalizing I with
  | zero =>
    refine ⟨Set.univ,Set.univ_nonempty,?_,?_⟩
    · simp [totalLog,sizeLog,Set.ncard_univ]
    intro i _ j _ k _ l _
    have := hp i j k l
    rw [pow_zero,abs_lt] at this
    omega
  | succ m ih =>
    obtain ⟨S,⟨u,hu⟩,hs,he⟩ := even_block M hm hr b
    let a : S := ⟨u,hu⟩
    have : Nonempty S := ⟨a⟩
    change EvenOn M S at he
    have hm' (i j : S) : |half M a i j| ≤ (K:ℤ) := by
      have := half_entry he a i j
      rw [abs_le]
      have := abs_le.mp (hk i j a a)
      omega
    have hk' (i j k l : S) : |mixed (half M a) i j k l| ≤ (K:ℤ) := by
      have := mixed_half he a i j k l
      rw [abs_le]
      have := abs_le.mp (hk i j k l)
      omega
    have hp' (i j k l : S) : |mixed (half M a) i j k l| < (2:ℤ)^m := by
      have := mixed_half he a i j k l
      have h := hp i j k l
      rw [pow_succ,abs_lt] at h
      rw [abs_lt]
      omega
    obtain ⟨T,ht,ht',hz⟩ := ih _ hm' ((half_rank he a).trans hr) hk' hp'
    refine ⟨Subtype.val '' T,ht.image _,?_,?_⟩
    · have hi : sizeLog (Subtype.val '' T : Set I) = sizeLog T := by
        rw [sizeLog,Set.ncard_image_of_injective T Subtype.val_injective,sizeLog]
      rw [hi,Nat.cast_succ]
      change sizeLog S ≤ _ at ht'
      linarith only [hs,ht']
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ _ ⟨k,hk₀,rfl⟩ _ ⟨l,hl,rfl⟩
    rw [← mixed_half he a i j k l,hz i hi j hj k hk₀ l hl,mul_zero]

theorem zero_block (b : ℕ) (M : Matrix I I ℤ) (hm : ∀ i j, |M i j| ≤ (K:ℤ))
    (hr : rankOverReal M ≤ n) :
    ∃ T : Set I, T.Nonempty ∧ totalLog I ≤ sizeLog T +
      ((Nat.log 2 (4*K) + 1 : ℕ) : ℝ) * stepCost n (4*K) b ∧ ZeroOn M T := by
  have hk (i j k l : I) : |mixed M i j k l| ≤ ((4*K:ℕ):ℤ) := by
    rw [abs_le]
    unfold mixed
    have := abs_le.mp (hm i j)
    have := abs_le.mp (hm i l)
    have := abs_le.mp (hm k j)
    have := abs_le.mp (hm k l)
    omega
  refine zero_block_aux _ b M (fun i j => ?_) hr hk (fun i j k l => (hk i j k l).trans_lt ?_)
  · have := hm i j
    omega
  · exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*K)

end Bernoulli.Parity
