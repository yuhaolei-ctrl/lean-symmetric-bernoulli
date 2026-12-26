module

public import Bernoulli.FreeCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous control of the terminal profile for every modulus
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Module

variable {K I J : Type} [Field K] [Fintype I] [Fintype J] {r : ℕ}

theorem corner_bound (K : Type) [Field K] (I : Type) [Fintype I] (e : Fin r ↪ I) :
    prob (Free K e) ≤ (1/2:ℝ)^((r+1).choose 2) := by
  classical
  apply prob_randomize_le _ (principalFlip e)
  intro A
  let P : Sample (Fin r) → Prop := fun b => Free K e (principalFlip e b A)
  have hi : Function.Injective (fun _ : Subtype P => ()) := by
    intro a b _
    apply Subtype.ext
    apply (principalRead e A).injective
    rw [← principal_sub,← principal_sub]
    exact corner_unique e a.property b.property fun i j h =>
      (principal_off _ _ _ h).trans (principal_off _ _ _ h).symm
  have hu := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := Unit),Fintype.card_unit] at hu
  change prob P ≤ _
  rw [prob,card_sample,Nat.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)

theorem corner_tail (K : Type) [Field K] (I : Type) [Fintype I] (r : ℕ) :
    prob (fun A : Sample I => r ≤ defect (binary K A)) ≤
      (Fintype.card I:ℝ)^r * (1/2:ℝ)^((r+1).choose 2) := by
  classical
  have hi : Function.Injective (fun f : Fin r ↪ I => (f : Fin r → I)) :=
    fun _ _ h => Function.Embedding.ext fun i => congrFun h i
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fin] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity : 0 ≤ (1/2:ℝ)^((r+1).choose 2)) |>.trans_eq (by rw [Nat.cast_pow]))
  rw [← card_univ]
  refine le_trans (prob_mono ?_) (prob_union_le univ (Free K) _ fun e _ => corner_bound K I e)
  intro A h
  obtain ⟨e,he⟩ := free_coords A h
  exact ⟨e,mem_univ _,he⟩

variable {n : ℕ}

def Positive (r : ℕ) (A : Sample (Fin n)) :=
  ¬BitSingular A ∧ ∃ q : ℕ, ∃ _ : NeZero q, 0 < W (nullGroup q A) r

theorem terminal_tail (n r : ℕ) :
    prob (Positive (n := n) r) ≤
      (n.factorial:ℝ) * ((n:ℝ)^r * (1/2:ℝ)^((r+1).choose 2)) := by
  classical
  let P := fun (p : ℕ) (A : Sample (Fin n)) =>
    ∃ _ : Fact p.Prime, r < defect (binary (ZMod p) A)
  have ht (p : ℕ) (_ : p ∈ Icc 1 n.factorial) :
      prob (P p) ≤ (n:ℝ)^r * (1/2:ℝ)^((r+1).choose 2) := by
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      have h := corner_tail (ZMod p) (Fin n) r
      rw [Fintype.card_fin] at h
      exact (prob_mono (fun A h => le_of_lt (Exists.choose_spec h))).trans h
    · have he : P p = fun _ => False := by
        funext A
        exact propext ⟨fun h => hp h.choose.out,False.elim⟩
      rw [he,prob_false]
      positivity
  have hu := prob_union_le (Icc 1 n.factorial) P _ ht
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  refine le_trans (prob_mono ?_) hu
  rintro A ⟨ha,q,hq,h⟩
  obtain ⟨p,hp,hpn,hr⟩ := defect_witness ha h
  exact ⟨p,mem_Icc.mpr ⟨hp.out.pos,hpn.trans (intBits_det_le A)⟩,hp,hr⟩

end Bernoulli.Profile
