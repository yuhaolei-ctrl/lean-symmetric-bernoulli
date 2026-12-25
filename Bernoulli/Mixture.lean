module

public import Bernoulli.GridPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recording the input vectors that form a digit word

In addition to the coordinate bounds, keep an upper bound on the
number of input differences in the sum. This controls bilinear
forms on the resulting set.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module
open scoped Pointwise

variable {I J : Type} {x : J → I → ℤ} {S : Set J} {u v : I → ℤ} {m k b : ℕ}

inductive Mixture (x : J → I → ℤ) (S : Set J) : ℕ → (I → ℤ) → Prop
  | zero : Mixture x S 0 0
  | diff {i j : J} : i ∈ S → j ∈ S → Mixture x S 1 (x i - x j)
  | add {m k : ℕ} {u v : I → ℤ} :
      Mixture x S m u → Mixture x S k v → Mixture x S (m+k) (u+v)
  | weaken {m k : ℕ} {v : I → ℤ} : Mixture x S m v → m ≤ k → Mixture x S k v

theorem Mixture.neg (h : Mixture x S m v) : Mixture x S m (-v) := by
  induction h with
  | zero => rw [neg_zero]; exact .zero
  | diff hi hj => rw [neg_sub]; exact .diff hj hi
  | add _ _ ha hb => rw [neg_add]; exact .add ha hb
  | weaken _ hh ih => exact .weaken ih hh

theorem Mixture.sub (hu : Mixture x S m u) (hv : Mixture x S k v) :
    Mixture x S (m+k) (u-v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem Mixture.bound (h : Mixture x S m v) (hx : ∀ j i, |x j i| ≤ 1) (i : I) :
    |v i| ≤ ((2*m:ℕ):ℤ) := by
  induction h with
  | zero => simp
  | @diff j l hj hl =>
    rw [Pi.sub_apply,abs_le]
    have := abs_le.mp (hx j i)
    have := abs_le.mp (hx l i)
    omega
  | add _ _ ha hb =>
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by rw [Nat.left_distrib,Nat.cast_add]))
  | weaken _ hh ih => omega

variable [Fintype I]

theorem mixture_digit (a : S) (m : ℕ) :
    ∀ y ∈ sums (residues x a) m, ∃ w : lattice x S, reduce _ w = y ∧
      Mixture x S (2^m) w.val := by
  induction m with
  | zero =>
    rintro _ ⟨j,rfl⟩
    exact ⟨diffPoint x a j,rfl,Mixture.diff j.property a.property⟩
  | succ m ih =>
    rintro _ ⟨y,hy,z,hz,rfl⟩
    obtain ⟨v,hv,h1⟩ := ih y hy
    obtain ⟨w,hw,h2⟩ := ih z hz
    refine ⟨v+w,by rw [map_add,hv,hw],?_⟩
    rw [pow_succ',two_mul]
    exact h1.add h2

theorem mixture_words {A : Set (Residue (lattice x S))} (d : A → lattice x S)
    (hd : ∀ a, reduce _ (d a) = a.val) (hh : ∀ a, Mixture x S k (d a).val) (m : ℕ) :
    ∃ v : (Fin m → A) → lattice x S, Function.Injective v ∧
      ∀ u, Mixture x S ((2^m-1)*k) (v u).val := by
  let L := lattice x S
  induction m with
  | zero =>
    refine ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro u
    rw [pow_zero,tsub_self,zero_mul]
    exact .zero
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
    intro u
    have he : (2^(m+1)-1)*k = k + ((2^m-1)*k + (2^m-1)*k) := by
      have : 0 < (2:ℕ)^m := Nat.two_pow_pos _
      have ht : 2^(m+1)-1 = 1+((2^m-1)+(2^m-1)) := by rw [pow_succ]; omega
      rw [ht,Nat.add_mul,one_mul,Nat.add_mul]
    rw [he]
    exact (hh (u 0)).add ((hv (Fin.tail u)).add (hv (Fin.tail u)))

end Bernoulli.Parity
