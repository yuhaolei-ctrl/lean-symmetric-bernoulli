module

public import Bernoulli.ThreePositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A coordinate vector corrected on the ordinary block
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

structure Surface (A : Sample (Pos n)) (e : Transfer.Triple n ≃ Pos n)
    (p : Pos n) (v : Full n) : Prop where
  project : ∀ y, v ⬝ᵥ y = y p + down e v ⬝ᵥ down e y
  supported : down e (bits A *ᵥ v) = 0

theorem left_surface (hl : v (lef e) = 1) (hr : v (rig e) = 0) (hk : v (head e) = 0)
    (hm : down e (bits A *ᵥ v) = 0) : Surface A e (lef e) v := by
  refine ⟨fun y => ?_,hm⟩
  rw [dot_parts e,hl,hr,hk,one_mul,zero_mul,zero_mul,zero_add,zero_add]

theorem right_surface (hl : v (lef e) = 0) (hr : v (rig e) = 1) (hk : v (head e) = 0)
    (hm : down e (bits A *ᵥ v) = 0) : Surface A e (rig e) v := by
  refine ⟨fun y => ?_,hm⟩
  rw [dot_parts e,hl,hr,hk,one_mul,zero_mul,zero_mul,zero_add,zero_add]

theorem head_surface (hl : v (lef e) = 0) (hr : v (rig e) = 0) (hk : v (head e) = 1)
    (hm : down e (bits A *ᵥ v) = 0) : Surface A e (head e) v := by
  refine ⟨fun y => ?_,hm⟩
  rw [dot_parts e,hl,hr,hk,one_mul,zero_mul,zero_mul,zero_add,zero_add]

theorem Surface.row (hv : Surface A e p v) (i : Pos n) :
    (bits A *ᵥ v) i = bits A i p + colVec (leafAt A e i) ⬝ᵥ down e v := by
  rw [mulVec,dotProduct_comm,hv.project,dotProduct_comm]
  rfl

theorem Surface.ordinary_eq (hv : Surface A e p v) :
    bits (base A e) *ᵥ down e v = -colVec (leafAt A e p) := by
  ext i
  have he := congrFun hv.supported i
  rw [down,hv.row,bits_symm A (ord e i) p] at he
  change colVec (leafAt A e p) i + (bits (base A e) *ᵥ down e v) i = 0 at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

theorem Surface.solve (hv : Surface A e p v) (hd : ¬BitSingular (base A e)) :
    solveCol (base A e) (leafAt A e p) = -down e v := by
  symm
  exact solveCol_unique hd (by rw [mulVec_neg,hv.ordinary_eq,neg_neg])

theorem Surface.zero (hv : Surface A e p v)
    (hn : x (head e) = 0) (hl : x (lef e) = 0) (hr : x (rig e) = 0)
    (hc : down e (bits A *ᵥ x) = 0) : (bits A *ᵥ x) p = 0 := by
  have he := dot_sym A v x
  rw [hv.project,hc,dotProduct_zero,add_zero,dot_parts e,hn,hl,hr,hv.supported,
    dotProduct_zero,zero_mul,zero_mul,zero_mul,zero_add,zero_add,zero_add] at he
  exact he

end Bernoulli.Pole
