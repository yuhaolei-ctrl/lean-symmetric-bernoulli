module

public import Bernoulli.LayerPaths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A first-moment estimate independent of the dyadic level
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}
variable {U V' : MapR n}
variable {γ : Gauge X} {α β ε δ : ℝ} {M : ℕ}
variable {ζ : ℤ × ℤ}
variable {b₀ : Bool}
variable {r s : Trip n} {B : Label} {w : Base (Fin n)} {Zs : Finset (Trip n)}
open Bernoulli.Profile
variable {L₀ : Form n} {T₀ : MapR n} {a₁ a₂ : Idx n → ℤ}
variable {d₀ : ℕ}
variable {o : Source n} {Z : Finset (Source n)}

noncomputable def layerCost (n l : ℕ) (K : ℝ) :=
  4096 * codeCost K * (n+1) * (420*(l:ℝ)+3)^4 * unitCost * total n

theorem layerCost_pos (n l : ℕ) (K : ℝ) : 0 < layerCost n l K := by
  unfold layerCost
  have := codeCost_pos K
  have := unitCost_pos
  have := total_pos n
  positivity

theorem visit_price (hp : Selection d₀ p) (n l : ℕ) :
    expenseAt n l (2*d₀) p ≤ 256*(420*(l:ℝ)+3)^4*unitCost * total n := by
  rw [expenseAt,visits]
  refine mul_le_mul_of_nonneg_right ?_ (total_pos n).le
  push_cast
  have he : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hd : 2*(d₀:ℝ) ≤ 16*(p:ℝ) := by exact_mod_cast (by have := hp.enough; omega :
    2*d₀ ≤ 16*p)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hd (sq_nonneg ((420:ℝ)*l+3))) 2)
      (div_nonneg unitCost_pos.le (by positivity))).trans_eq ?_
  field_simp
  ring

theorem layer_cost (hZ : ∀ o ∈ Z, Layer o H l u v K d₀) (hw : Tower n l u v t)
    (hk : Budget n K) (ht : Terminal t H) (hd : 0 < d₀) :
    ∑ o ∈ Z, (capacity K o:ℝ) ≤ layerCost n l K := by
  by_cases hn : Z.Nonempty
  · obtain ⟨p,hp⟩ := select_prime hd
    obtain ⟨T,hT,hh⟩ := layer_paths hZ hw.first hk hp
    have hb := (all_trips hk hw.first.base ht hp.kind (layer_limit hZ hw hp hn) hh).trans
      (mul_le_mul_of_nonneg_left (visit_price hp n l) (mul_nonneg (codeCost_pos K).le
        (by positivity)))
    have hs (o) (ho : o ∈ Z) : (capacity K o:ℝ) ≤ 16*p := by
      exact_mod_cast (show capacity K o ≤ 16*p by
        have := (hZ o ho).high
        have := hp.enough
        omega)
    refine (sum_le_sum hs).trans ?_
    rw [sum_const,nsmul_eq_mul,layerCost]
    have he : (#Z:ℝ)*p ≤ #T := by exact_mod_cast hT
    linarith only [he,hb]
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  exact (layerCost_pos _ _ _).le

end Bernoulli.Plane
