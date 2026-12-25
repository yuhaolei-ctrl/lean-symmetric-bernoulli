module

public import Bernoulli.Compression
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform tail on a rational subspace, independent of ambient dimension
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Filter

variable {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {q k n : ℕ} [Fact q.Prime]

theorem principal_uniform (e : κ ↪ ι) (P : Sample κ → Prop) :
    prob (fun A => P (sub A e)) = prob P := by
  rw [prob_randomize _ (principalFlip e)]
  have he (A : Sample ι) : prob (fun b => P (sub (principalFlip e b A) e)) = prob P :=
    prob_equiv (principalRead e A) fun b => by rw [principal_sub]
  simp_rw [he]
  exact mean_const _

theorem tail_submatrix (T : Matrix ι ι K) (e : κ ↪ ι)
    (he : Fintype.card ι ≤ Fintype.card κ + 1) (k : ℕ) :
    prob (fun A => k ≤ defect (binary K A + T)) ≤
      prob (fun A => k-1 ≤ defect (binary K A + T.submatrix e e)) := by
  rw [← principal_uniform e (fun A => k-1 ≤ defect (binary K A + T.submatrix e e))]
  apply prob_mono
  intro A hA
  let D := binary K A + T
  change k ≤ defect D at hA
  change k-1 ≤ defect (D.submatrix e e)
  have hr := D.rank_submatrix_le e e
  have h1 := rank_defect D
  have h2 := rank_defect (D.submatrix e e)
  omega

theorem large_mod_exists (hmin : 200000 ≤ k) (hmax : k ≤ Fintype.card ι) :
    ∃ q : ℕ, ∃ _ : Fact q.Prime, ∀ T : Matrix ι ι (ZMod q),
      prob (fun A => k ≤ defect (binary (ZMod q) A + T)) ≤
        (1/2:ℝ)^(Fintype.card ι*(k/200000)) := by
  let a := Fintype.card ι / 2
  have hn : Fintype.card (Fin a ⊕ Fin a) = 2*a := by simp [two_mul]
  have hlo : 2*a ≤ Fintype.card ι := by unfold a; omega
  have hhi : Fintype.card ι ≤ 2*a+1 := by unfold a; omega
  let e := Function.Embedding.nonempty_of_card_le (hn.le.trans hlo) |>.some
  have hk : k-1 ≤ 2*Fintype.card (Fin a) := by rw [Fintype.card_fin]; omega
  obtain ⟨p,hp,hf,_⟩ := field_exists (block_parameters (by omega : 100000 ≤ k-1) hk).1
  have hf' : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hf',fun T => ?_⟩
  refine (tail_submatrix T e (by omega) k).trans
    ((mod_block_large hf (by omega) hk (T.submatrix e e)).trans ?_)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem compression_large (W : Matrix ι κ ℤ)
    (hw : Function.Injective (W.map (Int.castRingHom ℝ)).mulVec) (k : ℕ) :
    compressionTail W k ≤ (1/2:ℝ)^(Fintype.card κ*(k/200000)) := by
  by_cases hk : 200000 ≤ k
  · by_cases hmax : k ≤ Fintype.card κ
    · obtain ⟨q,hq,ht⟩ := large_mod_exists hk hmax
      exact compression_transfer W hw (q := q) (fun T _ => ht T)
    have he : compressionTail W k = 0 := by
      apply prob_of_empty
      intro A ha
      exact hmax (ha.trans (defect_le _))
    rw [he]
    positivity
  rw [show k / 200000 = 0 by omega,mul_zero,pow_zero]
  exact prob_le_one _

theorem compression_one (hn : 137438953472 ≤ n)
    (W : Matrix ι (Fin n) ℤ) (hw : Function.Injective (W.map (Int.castRingHom ℝ)).mulVec) :
    compressionTail W 1 ≤ n * (5 * (1/2:ℝ)^(n/549755813888)) := by
  have hm : 0 < linearBits (n/2) := by unfold linearBits; omega
  obtain ⟨p,hp,hf,_⟩ := field_exists hm
  have : Fact p.Prime := ⟨hp⟩
  have hk : 4 * (n/549755813888) ≤ linearBits (n/2) := by unfold linearBits; omega
  apply compression_transfer W hw (q := p)
  intro T hs
  exact le_trans (prob_mono fun _ he => defect_pos.mp he)
    (shifted_singular_mod hf (seed_linear_ok hm) hk T hs)

theorem compression_exp :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Matrix ι (Fin n) ℤ),
      Function.Injective (W.map (Int.castRingHom ℝ)).mulVec →
      ∀ k : ℕ, compressionTail W k ≤ (1/2:ℝ)^(n*k/1152921504606846976) := by
  filter_upwards [exponential_absorb,eventually_ge_atTop 137438953472] with n he hn
  intro ι _ _ W hw k
  rcases k.eq_zero_or_pos with hk|hp
  · rw [hk,mul_zero,Nat.zero_div,pow_zero]
    exact prob_le_one _
  by_cases hk : k < 200000
  · have hl : compressionTail W k ≤ compressionTail W 1 :=
      prob_mono fun _ ha => le_trans hp ha
    refine (hl.trans ((compression_one hn W hw).trans he)).trans ?_
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have h1 := Nat.mul_le_mul_left n hk.le
    omega
  refine (compression_large W hw k).trans ?_
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left n (show k ≤ k/200000 * 400000 by omega)
  rw [← mul_assoc] at h1
  omega

end Bernoulli
