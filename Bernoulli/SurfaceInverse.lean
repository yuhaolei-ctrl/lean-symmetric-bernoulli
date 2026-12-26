module

public import Bernoulli.SurfaceVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three corrected vectors certify nonsingularity of the remaining principal block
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
open Bernoulli.Exchange Bernoulli.Frame
variable {e : Transfer.Triple n ≃ Pos n} {p t₀ : Pos n} {b₀ : Fin n → ℝ}
set_option maxHeartbeats 500000

theorem extend_three (e : Transfer.Triple n ≃ Pos n) (b : Fin n → ℝ) :
    ∃ x : Full n, x (head e) = 0 ∧ x (lef e) = 0 ∧ x (rig e) = 0 ∧ down e x = b := by
  refine ⟨pad (pad (pad b)) ∘ e.symm,?_,?_,?_,?_⟩
  · rw [head,Function.comp_apply,Equiv.symm_apply_apply,pad_head]
  · rw [lef,Function.comp_apply,Equiv.symm_apply_apply]; rfl
  · rw [rig,Function.comp_apply,Equiv.symm_apply_apply]; rfl
  ext i
  rw [down,ord,Function.comp_apply,Equiv.symm_apply_apply]; rfl

structure BasisAt (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n)
    (v w z : Full n) : Prop where
  l : Surface A e (lef e) v
  r : Surface A e (rig e) w
  h : Surface A e (head e) z

theorem BasisAt.invertible (hf : BasisAt A e v w z)
    (H : Data A u) (hk : u (head e) ≠ 0) : ¬BitSingular (base A e) := by
  intro hs
  obtain ⟨b,hb,he⟩ := exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨x,hn,hl,hr,hx⟩ := extend_three e b
  have hc : down e (bits A *ᵥ x) = 0 := by
    ext i
    rw [bits_down,hn,hr,hl,hx,he,mul_zero,mul_zero,mul_zero,zero_add,zero_add,zero_add]
  have hy : bits A *ᵥ x = 0 := by
    ext p
    rcases cases_three e p with rfl|rfl|rfl|⟨i,rfl⟩
    · exact hf.h.zero hn hl hr hc
    · exact hf.r.zero hn hl hr hc
    · exact hf.l.zero hn hl hr hc
    exact congrFun hc i
  have hz : x = 0 := H.col_unique hk hn rfl (by rw [hy,mulVec_zero])
  exact hb (hx.symm.trans (by rw [hz]; rfl))

noncomputable def reduced (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n)
    (p q : Pos n) :=
  bits A p q - colVec (leafAt A e p) ⬝ᵥ solveCol (base A e) (leafAt A e q)

theorem Surface.reduced_eq (hv : Surface A e p v) (hd : ¬BitSingular (base A e)) (q : Pos n) :
    reduced A e q p = (bits A *ᵥ v) q := by
  rw [reduced,hv.solve hd,dotProduct_neg,sub_neg_eq_add,hv.row]

theorem Surface.energy_le (hv : Surface A e p v) (hd : ¬BitSingular (base A e)) :
    energy (solveCol (base A e) (leafAt A e p)) ≤ energy v := by
  rw [hv.solve hd,← neg_one_smul ℝ,energy_smul]
  simpa using down_le e v

end Bernoulli.Pole
