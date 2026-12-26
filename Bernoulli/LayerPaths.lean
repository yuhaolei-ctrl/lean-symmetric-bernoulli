module

public import Bernoulli.PlaneCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An injective collection of exchanges out of each dyadic layer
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

def fromSource (r : Trip n) : Source n := (r.A,r.L)

theorem Layer.paths (h : Layer o H l u v K d₀) (hz : Zone n l u)
    (hk : Budget n K) (hp : Selection d₀ p) :
    ∃ T : Finset (Trip n), p ≤ #T ∧ ∀ r ∈ T, fromSource r = o ∧ Travels r H l u v K (2*d₀) p := by
  classical
  obtain ⟨S,F,hf,hs⟩ := h.obtain_family hz (hp.pos.trans_le hp.small)
  obtain ⟨V,hv,hm⟩ := hf.marked hp hs
  choose Q hQ using fun P : V => (hm P.val P.property).2.2
  let f := fun P : V => (⟨o.1,o.2,P.val,Q P⟩ : Trip n)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Trip.P h)
  refine ⟨univ.image f,?_,?_⟩
  · rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  intro r hr
  obtain ⟨P,_,rfl⟩ := mem_image.mp hr
  have hP := hm P.val P.property
  exact ⟨rfl,h.pass,⟨_,_,hf,hP.1,(hQ P).1⟩,hP.2.1,(hQ P).2.1,h.limited hz hk,(hQ P).2.2⟩

theorem layer_paths (hZ : ∀ o ∈ Z, Layer o H l u v K d₀) (hz : Zone n l u)
    (hk : Budget n K) (hp : Selection d₀ p) :
    ∃ T : Finset (Trip n), #Z*p ≤ #T ∧ ∀ r ∈ T, Travels r H l u v K (2*d₀) p := by
  classical
  choose T ht hm using fun o : Z => (hZ o.val o.property).paths hz hk hp
  refine ⟨univ.biUnion T,?_,?_⟩
  · have he : (↑(univ : Finset Z) : Set Z).PairwiseDisjoint T := by
      intro a _ b _ hn
      exact disjoint_left.mpr fun r ha hb => hn (Subtype.ext
        ((hm a r ha).1.symm.trans (hm b r hb).1))
    rw [card_biUnion he]
    simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_coe] using
      sum_le_sum (s := univ) (fun o _ => ht o)
  intro r hr
  obtain ⟨o,_,ho⟩ := mem_biUnion.mp hr
  exact (hm o _ ho).2

theorem layer_limit (hZ : ∀ o ∈ Z, Layer o H l u v K d₀) (hw : Tower n l u v t)
    (hp : Selection d₀ p) (hn : Z.Nonempty) : p ≤ limit (n+1) t := by
  obtain ⟨o,ho⟩ := hn
  have he := (hZ _ ho).low
  have hh : (p:ℝ) ≤ exp (4*band n u 1) :=
    (Nat.cast_le.mpr (hp.small.trans he)).trans (capacity_bound (hZ _ ho).pass hw.first K)
  have ht : 0 < (limit (n+1) t:ℝ) := Nat.cast_pos.mpr (by have := hw.last.limit_large; omega)
  suffices (p:ℝ) ≤ limit (n+1) t by exact_mod_cast this
  exact hh.trans ((exp_le_exp.mpr (by linarith only [hw.big_limit,band_pos n u 1])).trans_eq
    (exp_log ht))

end Bernoulli.Plane
