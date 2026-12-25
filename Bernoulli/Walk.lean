module

public import Bernoulli.Correlation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A bit sum on a subset of coordinates

Adding a bit with coefficient `a` averages the collision probability and
the correlation at the translate `a`.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι G : Type} [AddCommGroup G]

/-- A coefficient selected by a bit. -/
def pick (a : G) (b : Bool) : G := if b then a else 0

@[simp] theorem pick_true (a : G) : pick a true = a := rfl
@[simp] theorem pick_false (a : G) : pick a false = 0 := rfl

/-- Sum of the coefficients selected inside `I`. -/
def walk (v : ι → G) (I : Finset ι) (x : ι → Bool) : G :=
  ∑ i ∈ I, pick (v i) (x i)

theorem walk_congr {v w : ι → G} {I : Finset ι} (e : ∀ i ∈ I, v i = w i) :
    walk v I = walk w I := by
  funext x
  exact sum_congr rfl fun i hi => by rw [e i hi]

theorem walk_bits {x y : ι → Bool} {I : Finset ι} (v : ι → G) (e : ∀ i ∈ I, x i = y i) :
    walk v I x = walk v I y := by
  exact sum_congr rfl fun i hi => by rw [e i hi]

variable [DecidableEq ι]

theorem walk_update (v : ι → G) {i : ι} {I : Finset ι} (hi : i ∉ I) (b : Bool)
    (x : ι → Bool) :
    walk v (insert i I) (Function.update x i b) = walk v I x + pick (v i) b := by
  have he : walk v I (Function.update x i b) = walk v I x := by
    refine walk_bits _ fun j hj => Function.update_of_ne ?_ _ _
    exact fun h => hi (h ▸ hj)
  unfold walk at he ⊢
  rw [sum_insert hi,Function.update_self,he,add_comm]

/-- Swap two bits at the same index in two independent words. -/
def swapTwo (i : ι) :
    (Bool × Bool) × ((ι → Bool) × (ι → Bool)) ≃
    (Bool × Bool) × ((ι → Bool) × (ι → Bool)) :=
  let f := fun p : (Bool × Bool) × ((ι → Bool) × (ι → Bool)) =>
    ((p.2.1 i,p.2.2 i),(Function.update p.2.1 i p.1.1,Function.update p.2.2 i p.1.2))
  have h : Function.Involutive f := by
    rintro ⟨⟨a,b⟩,x,y⟩
    simp [f]
  ⟨f,f,h,h⟩

theorem prob_snd {X Y : Type} [Finite X] [Finite Y] [Nonempty X] (P : Y → Prop) :
    prob (fun p : X × Y => P p.2) = prob P := by
  exact (prob_equiv (Equiv.prodComm X Y) (Q := fun p => P p.1) (fun _ => Iff.rfl)).trans
    (prob_fst P)

theorem mean_pair_bool (f : Bool × Bool → ℝ) :
    mean f = (f (false,false) + f (false,true) + f (true,false) + f (true,true))/4 := by
  rw [mean,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Nat.card_eq_fintype_card]
  norm_num
  ring

variable [Fintype ι]

theorem collision_insert (v : ι → G) {i : ι} {I : Finset ι} (hi : i ∉ I) :
    collision (walk v (insert i I)) =
      (collision (walk v I) + corr (walk v I) (v i))/2 := by
  let f := walk v I
  let F := walk v (insert i I)
  let P := fun (t : Bool × Bool) (p : (ι → Bool) × (ι → Bool)) =>
    f p.1 + pick (v i) t.1 = f p.2 + pick (v i) t.2
  have e : collision F = mean (fun t => prob (P t)) := by
    rw [collision,agree,← prob_snd (X := Bool × Bool),← prob_prod P]
    symm
    apply prob_equiv (swapTwo i)
    rintro ⟨⟨a,b⟩,x,y⟩
    change f x + pick (v i) a = f y + pick (v i) b ↔
      walk v (insert i I) (Function.update x i a) =
      walk v (insert i I) (Function.update y i b)
    rw [walk_update v hi,walk_update v hi]
  have hff : prob (P (false,false)) = collision f := by
    apply prob_congr
    intro p
    simp [P]
  have htt : prob (P (true,true)) = collision f := by
    apply prob_congr
    intro p
    simp [P]
  have hft : prob (P (false,true)) = corr f (v i) := by
    apply prob_congr
    intro p
    simp [P]
  have htf : prob (P (true,false)) = corr f (v i) := by
    rw [← hft]
    apply prob_equiv (Equiv.prodComm _ _)
    intro p
    exact eq_comm
  change collision F = (collision f + corr f (v i))/2
  rw [e,mean_pair_bool]
  rw [hff,htt,hft,htf]
  ring

end Bernoulli
