module

public import Bernoulli.FamilyReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting a matrix equation to a punctured set of indices
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}

omit [DecidableEq I] in
theorem image_relabel {J : Type} [Fintype J] (e : J ≃ I) (A : Sample I) (v : I → ℝ) :
    bits (relabel e A) *ᵥ (v ∘ e) = (bits A *ᵥ v) ∘ e := by
  rw [bits_relabel,submatrix_mulVec_equiv,Function.comp_assoc,e.self_comp_symm,Function.comp_id]

def omitAt (k : Pos n) (v : Full n) := tailVec (v ∘ moveFirst k)

theorem omit_entry (k : Pos n) (v : Full n) (i : Fin (n+2)) :
    omitAt k v i = v (k.succAbove i) := by
  rw [omitAt,tailVec,Function.comp_apply,moveFirst_inr]

theorem omit_energy (hk : v k = 0) : energy (omitAt k v) = energy v := by
  have he := energy_split (v ∘ moveFirst k)
  rw [energy_comp,Function.comp_apply,moveFirst_inl,hk,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_add] at he
  exact he.symm

theorem omit_image (A : Sample (Pos n)) (hk : v k = 0) :
    omitAt k (bits A *ᵥ v) = bits (minor A k) *ᵥ omitAt k v := by
  have he := tail_mul (core (exposed A k)) (row (inl ()) (exposed A k)) (v ∘ moveFirst k)
  rw [border_core,exposed,image_relabel,Function.comp_apply,moveFirst_inl,hk,
    zero_smul,zero_add] at he
  exact he

theorem dot_split (k : Pos n) (u v : Full n) :
    u ⬝ᵥ v = u k * v k + omitAt k u ⬝ᵥ omitAt k v := by
  rw [dotProduct,← Equiv.sum_comp (moveFirst k) (fun i => u i * v i),
    Fintype.sum_sum_type,Fintype.sum_unique]
  change u (moveFirst k (inl ())) * v (moveFirst k (inl ())) +
    omitAt k u ⬝ᵥ omitAt k v = _
  rw [moveFirst_inl]

theorem omit_inj (hk : u k ≠ 0) (hx : u ⬝ᵥ x = 0) (hy : u ⬝ᵥ y = 0)
    (he : omitAt k x = omitAt k y) : x = y := by
  rw [dot_split k,he] at hx
  rw [dot_split k] at hy
  have hf : x k = y k := mul_left_cancel₀ hk (add_right_cancel (hx.trans hy.symm))
  apply (moveFirst k).surjective.injective_comp_right
  ext i
  rcases i with ⟨⟨⟩⟩|i
  · simpa only [Function.comp_apply,moveFirst_inl] using hf
  exact congrFun he i

end Bernoulli.Pole
