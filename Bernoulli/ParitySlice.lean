module

public import Bernoulli.ParityLift
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A slice that is spread in its own affine span

Maximize the log-cardinality of the indices kept, less a small price for
the log-cardinality of their affine span. Fibers over any linear quotient
give competing slices.
-/

@[expose] public section

namespace Bernoulli.Parity

open Finset Module Submodule

variable {I J V W : Type}

theorem log_fiber [Finite I] [Nonempty I] (f : I → J) :
    ∃ S : Set I, S.Nonempty ∧ (∀ i ∈ S, ∀ j ∈ S, f i = f j) ∧
      totalLog I ≤ sizeLog S + sizeLog (Set.range f) := by
  classical
  let := Fintype.ofFinite I
  let T := (Set.finite_range f).toFinset
  let C := fun j => univ.filter fun i => f i = j
  have ht : ∀ j, j ∈ T ↔ ∃ i, f i = j := by simp [T]
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨b,hb,hm⟩ := exists_max_image T (fun j => #(C j)) ⟨f i,(ht _).mpr ⟨i,rfl⟩⟩
  have he : #(@univ I _) ≤ #(C b) * #T := by
    have ha : Set.MapsTo f ↑(univ : Finset I) ↑T := fun j _ => (ht _).mpr ⟨j,rfl⟩
    rw [card_eq_sum_card_fiberwise ha]
    simpa only [sum_const,smul_eq_mul,mul_comm] using
      sum_le_sum (s := T) (f := fun j => #(C j)) (g := fun _ => #(C b)) hm
  have hp := card_pos.mpr (show (C b).Nonempty from by
    obtain ⟨a,ha⟩ := (ht b).mp hb
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
  have hq := card_pos.mpr (show T.Nonempty from ⟨b,hb⟩)
  refine ⟨↑(C b),Finset.coe_nonempty.mpr (card_pos.mp hp),?_,?_⟩
  · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [totalLog,sizeLog,sizeLog,Set.ncard_coe_finset,Set.ncard_eq_toFinset_card _ (Set.finite_range f)]
  change _ ≤ Real.log (#(C b):ℝ) + Real.log (#T:ℝ)
  rw [← Real.log_mul (by positivity) (by positivity)]
  have hi : 0 < Nat.card I := Nat.card_pos
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.card_eq_fintype_card,← card_univ]
  exact_mod_cast he

variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def directions (v : I → V) (A : Set I) : Submodule F V :=
  span F {x | ∃ i ∈ A, ∃ j ∈ A, x = v i - v j}

def shift (v : I → V) {A : Set I} (a i : A) : directions v A :=
  ⟨v i - v a,Submodule.subset_span ⟨i,i.property,a,a.property,rfl⟩⟩

theorem shift_sub (v : I → V) {A : Set I} (a i j : A) :
    (shift v a i - shift v a j).val = v i - v j := sub_sub_sub_cancel_right _ _ _

theorem directions_fiber {A : Set I} {v : I → V} {a : A}
    {f : directions v A →ₗ[F] W} {T : Set A}
    (h : ∀ i ∈ T, ∀ j ∈ T, f (shift v a i) = f (shift v a j)) :
    directions v (Subtype.val '' T) ≤ (LinearMap.ker f).map (directions v A).subtype := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
  exact ⟨shift v a i - shift v a j,LinearMap.mem_ker.mpr (by rw [map_sub,h i hi j hj,sub_self]),
    shift_sub v a i j⟩

variable [Finite V] [Finite W]

theorem totalLog_mono {U U' : Submodule F V} (h : U ≤ U') :
    totalLog U ≤ totalLog U' := by
  have h0 : 0 < Nat.card U := Nat.card_pos
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr
    (Nat.card_le_card_of_injective _ (Submodule.inclusion_injective h)))

theorem fiber_log_drop {A : Set I} {v : I → V} {a : A}
    {f : directions v A →ₗ[F] W} (hf : Function.Surjective f) {T : Set A}
    (h : ∀ i ∈ T, ∀ j ∈ T, f (shift v a i) = f (shift v a j)) :
    totalLog (directions v (Subtype.val '' T)) + totalLog W ≤ totalLog (directions v A) := by
  have he : Nat.card (LinearMap.ker f) * Nat.card W = Nat.card (directions v A) :=
    AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom) hf
  have hh := Nat.card_le_card_of_injective _ (Submodule.inclusion_injective (directions_fiber h))
  have hs : Function.Surjective
      (fun z : LinearMap.ker f => (⟨z.val.val,z.val,z.property,rfl⟩ :
        (LinearMap.ker f).map (directions v A).subtype)) := by
    rintro ⟨_,w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩
  have hl := (Nat.mul_le_mul_right (Nat.card W)
    (hh.trans (Nat.card_le_card_of_surjective _ hs))).trans_eq he
  have hx : 0 < Nat.card (directions v (Subtype.val '' T)) := Nat.card_pos
  have hy : 0 < Nat.card W := Nat.card_pos
  rw [totalLog,totalLog,totalLog,← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hl)

end Bernoulli.Parity
