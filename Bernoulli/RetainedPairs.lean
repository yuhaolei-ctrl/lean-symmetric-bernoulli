module

public import Bernoulli.CompletionCluster
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A probability bound for qualified columns on passing frames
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
variable {w₁ w₂ : Unit ⊕ Idx n → Bool}
variable {Y₀ : Finset (Row n)}

theorem pairs_fiber {T : Finset (PairRow n)} (ha : Active o H l u v) (hz : Zone n l u)
    (hk : Budget n K) (hy : ∀ x ∈ T, x.1 = o.1 ∧ Qualified K x.1 x.2 ∧
      (candidate x.1 x.2).z ∈ o.2) :
    #T ≤ capacity K o := by
  classical
  have hi : Set.InjOn (fun x : PairRow n => x.2) ↑T := by
    intro x hx y hy' he
    exact Prod.ext ((hy x hx).1.trans (hy y hy').1.symm) he
  rw [← card_image_of_injOn hi]
  refine qualified_card ha.pass ha.complete hz hk ?_
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  rw [← (hy x hx).1]
  exact (hy x hx).2

theorem retained_count (hw : Tower n l u v t) (hk : Budget n K) (ht : Terminal t H) :
    (Nat.card {x // RetainedPair H l u v K x}:ℝ) ≤ sumCost n l u K := by
  classical
  obtain ⟨g,hg⟩ := witnessed H l u v K
  let T := univ.filter (RetainedPair H l u v K)
  let Z := T.image g
  have ha (o) (ho : o ∈ Z) : Active o H l u v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
    exact (hg x (mem_filter.mp hx).2).2.1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he : Set.MapsTo g T Z := fun _ hx => mem_image_of_mem g hx
  change (#T:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  refine le_trans (sum_le_sum ?_) (capacity_sum ha hw hk ht)
  intro o ho
  apply Nat.cast_le.mpr
  refine pairs_fiber (ha _ ho) hw.first hk ?_
  intro x hx
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  have hh := (mem_filter.mp hx').2
  exact ⟨(hg x hh).1.symm,hh.2,(hg x hh).2.2⟩

noncomputable def retainedPrice (n l u : ℕ) (K : ℝ) :=
  10 * band n u 1 * (4096 * codeCost K * (n+1) * (420*(l:ℝ)+3)^4 * unitCost)

theorem row_bits (n : ℕ) : (Nat.card (Row n):ℝ) = 2^(n+3) := by
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp only [Idx,Twice,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  omega

theorem retained_bound (hw : Tower n l u v t) (hk : Budget n K) (ht : Terminal t H) :
    prob (RetainedPair H l u v K) ≤ (1/2:ℝ)^(n+3) * retainedPrice n l u K := by
  have he : 0 < (Nat.card (PairRow n):ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [prob,div_le_iff₀ he,Nat.card_prod (Sample (Idx n)) (Row n),Nat.cast_mul,row_bits]
  refine (retained_count hw hk ht).trans_eq ?_
  rw [_root_.one_div_pow,sumCost,layerCost,retainedPrice,total]
  field_simp

end Bernoulli.Plane
