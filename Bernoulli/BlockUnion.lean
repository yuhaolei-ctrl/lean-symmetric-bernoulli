module

public import Bernoulli.BlockPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the dense direction test over all choices of three subsets
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}
variable {X Y C : ℝ} {P : Finset (Fin n)}

def Detected (M : ℕ) (α h q : ℝ) (B : Sample (Fin n)) :=
  ∃ R S P, BlockTest M α h q R S P B

abbrev Subsets (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

theorem subsets_price (n : ℕ) :
    (Fintype.card (Subsets n):ℝ) ≤ exp (3*n) := by
  have h0 : (2:ℝ)^n ≤ exp n := by
    have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have ht := pow_le_pow_left₀ (by norm_num) he n
    rwa [← exp_nat_mul,mul_one] at ht
  simp only [Subsets,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (mul_le_mul h0 (mul_le_mul h0 h0 (by positivity) (by positivity))
    (by positivity) (by positivity)) ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

theorem block_small (hb : Budget α ε δ q h M) (hq : 0 < q) :
    Small (fun n => prob (Detected (n := n) M α h q)) := by
  refine poly_small (F := fun n => exp (-(3*(n:ℝ)))) (by decide : 4 ≤ 1000000)
    (Small.of_exp (by norm_num : (0:ℝ) < 3) (Eventually.of_forall (fun _ => le_rfl))) ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  let f := fun t : Subsets n => BlockTest M α h q t.1 t.2.1 t.2.2
  have hp := Exchange.union_total (Detected (n := n) M α h q) f
    (by rintro B ⟨R,S,P,he⟩; exact ⟨(R,S,P),he⟩)
    (fun t => block_estimate hb hq hn t.1 t.2.1 t.2.2)
  refine hp.trans ((mul_le_mul_of_nonneg_right (subsets_price n) (by positivity)).trans_eq ?_)
  rw [mul_left_comm,← exp_add,show 3*(n:ℝ) + -(6*n) = -(3*n) by ring]

end Bernoulli.Gap
