module

public import Bernoulli.CosetScore
import Mathlib.Tactic.Linarith

/-!
# Accumulating independent digits across quotient steps

A fiber has all its differences in the kernel of the current
quotient. One digit can therefore be appended to each of the old
representatives without introducing any coincidences.
-/

@[expose] public section

namespace Bernoulli.Parity

open Submodule Module

variable {I J T W : Type} [AddCommGroup W] {x : J → I → ℤ} {S : Set J}

theorem lattice_fiber {a : S} {A : Set S} {g : lattice x S →+ W}
    (h : ∀ i ∈ A, ∀ j ∈ A, g (diffPoint x a i) = g (diffPoint x a j)) :
    lattice x (Subtype.val '' A) ≤ (LinearMap.ker g.toIntLinearMap).map (lattice x S).subtype := by
  apply span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
  refine ⟨diffPoint x a i - diffPoint x a j,?_,?_⟩
  · change g (_ - _) = 0
    rw [map_sub,h i hi j hj,sub_self]
  · change (x i - x a) - (x j - x a) = _
    exact sub_sub_sub_cancel_right _ _ _

theorem Reps.append {L L' : Grid I} {v : T → I → ℤ} {R B : ℕ} {g : L →+ W}
    (hv : Reps L v R) (hl : L' ≤ (LinearMap.ker g.toIntLinearMap).map L.subtype)
    (w : W → L) (hw : ∀ y, g (w y) = y) (hb : ∀ y i, |(w y).val i| ≤ (B:ℤ)) :
    Reps L' (fun p : T × W => v p.1 + (w p.2).val) (R+B) := by
  constructor
  · rintro ⟨t,y⟩ i
    rw [Pi.add_apply,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hv.small _ _) (hb _ _))
  rintro ⟨t,y⟩ ⟨u,z⟩ he
  obtain ⟨r,hr,hr'⟩ := hl he
  change g r = 0 at hr
  change r.val = v t + (w y).val - (v u + (w z).val) at hr'
  have ht : t = u := by
    apply hv.separate
    rw [show v t - v u = r.val - ((w y).val - (w z).val) from by rw [hr']; abel]
    exact L.sub_mem r.property (L.sub_mem (w y).property (w z).property)
  subst u
  have hr0 : r = w y - w z := by
    apply Subtype.ext
    rw [hr']
    exact add_sub_add_left_eq_sub _ _ _
  rw [hr0,map_sub,hw,hw] at hr
  rw [sub_eq_zero.mp hr]

variable [Fintype I] [Module F W] [Finite W] {K : ℕ}

def stride (I : Type) [Fintype I] (K : ℕ) : ℕ := Fintype.card I * (2*K)

theorem Reps.next {v : T → I → ℤ} {t : ℕ}
    (hv : Reps (lattice x S) v (t * stride I K))
    (hx : ∀ j i, |x j i| ≤ (K:ℤ)) {a : S} {A : Set S}
    (f : Residue (lattice x S) →ₗ[F] W) (hf : Function.Surjective f)
    (h : ∀ i ∈ A, ∀ j ∈ A, f (reduce _ (diffPoint x a i)) = f (reduce _ (diffPoint x a j))) :
    ∃ v' : T × W → I → ℤ, Reps (lattice x (Subtype.val '' A)) v' ((t+1) * stride I K) := by
  let g := f.toAddMonoidHom.comp (reduce (lattice x S))
  have hg : Function.Surjective g := hf.comp (reduce_onto _)
  choose w hw hb using short_rep hx a g hg
  rw [Nat.succ_mul]
  refine ⟨_,hv.append (lattice_fiber (g := g) (a := a) h) w hw ?_⟩
  intro y i
  refine (hb y i).trans ?_
  rw [stride,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast quotient_dim f hf) (by positivity)

end Bernoulli.Parity
