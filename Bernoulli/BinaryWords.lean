module

public import Bernoulli.GridSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Distinct words in a lattice

Digits are short lattice vectors with distinct residues in L/2L.
They can be reused at every binary scale.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module
open scoped Pointwise

variable {I J : Type} [Fintype I] {L : Grid I} {K : ℕ} {x : J → I → ℤ} {S : Set J}

theorem short_digit (hx : ∀ j i, |x j i| ≤ (K:ℤ)) (a : S) (m : ℕ) :
    ∀ y ∈ sums (residues x a) m, ∃ w : lattice x S, reduce _ w = y ∧
      ∀ i, |w.val i| ≤ ((2^m * (2*K):ℕ):ℤ) := by
  induction m with
  | zero =>
    rintro _ ⟨j,rfl⟩
    refine ⟨diffPoint x a j,rfl,?_⟩
    intro i
    change |x j i - x a i| ≤ _
    rw [abs_le,pow_zero,one_mul]
    have := abs_le.mp (hx j i)
    have := abs_le.mp (hx a i)
    omega
  | succ m ih =>
    rintro _ ⟨y,hy,z,hz,rfl⟩
    obtain ⟨v,hv,h1⟩ := ih y hy
    obtain ⟨w,hw,h2⟩ := ih z hz
    refine ⟨v+w,by rw [map_add,hv,hw],?_⟩
    intro i
    rw [Submodule.coe_add,Pi.add_apply,pow_succ',mul_assoc,Nat.cast_mul,Nat.cast_ofNat,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 i) (h2 i))

theorem digit_words {A : Set (Residue L)} (d : A → L)
    (hd : ∀ a, reduce L (d a) = a.val) (hh : ∀ a i, |(d a).val i| ≤ (K:ℤ)) (m : ℕ) :
    ∃ v : (Fin m → A) → L, Function.Injective v ∧
      ∀ u i, |(v u).val i| ≤ (((2:ℤ)^m-1)*K) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    simp
  | succ m ih =>
    obtain ⟨v,hi,hv⟩ := ih
    let w : (Fin (m+1) → A) → L := fun u => v (Fin.tail u)
    let z : (Fin (m+1) → A) → L := fun u => d (u 0) + (w u + w u)
    have hz (u : Fin (m+1) → A) : reduce L (z u) = (u 0).val := by
      rw [show z u = _ from rfl,map_add,hd,reduce_double,add_zero]
    refine ⟨z,?_,?_⟩
    · intro u u' he
      have he0 : u 0 = u' 0 := Subtype.ext (by rw [← hz,← hz,he])
      unfold z at he
      rw [he0] at he
      have he1 : w u = w u' := by
        have ht := add_left_cancel he
        apply Subtype.ext
        funext i
        have h := congrArg (fun r : L => r.val i) ht
        simp only [Submodule.coe_add,Pi.add_apply] at h
        omega
      have he2 : Fin.tail u = Fin.tail u' := hi he1
      funext i
      exact Fin.cases he0 (congrFun he2) i
    intro u i
    unfold z w
    simp only [Submodule.coe_add,Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (hh _ _) ((abs_add_le _ _).trans
      (add_le_add (hv _ _) (hv _ _)))).trans_eq ?_)
    rw [pow_succ]
    ring

end Bernoulli.Parity
