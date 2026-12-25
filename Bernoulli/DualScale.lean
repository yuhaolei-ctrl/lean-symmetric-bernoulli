module

public import Bernoulli.BandGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The image of a system of finite characters
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

theorem mean_surjection (f : G →+ H) (hf : Function.Surjective f) (w : H → ℝ) :
    mean (fun x => w (f x)) = mean w := by
  let W := fun x : G => fun y : H => w (f x + y)
  have h1 (x) : mean (W x) = mean w := mean_equiv (Equiv.addLeft (f x)) (fun _ => rfl)
  have h2 (y) : mean (fun x => W x y) = mean (fun x => w (f x)) := by
    obtain ⟨z,rfl⟩ := hf y
    exact mean_equiv (Equiv.addRight z) fun x => by simp [W]
  have h := mean_comm W
  simp_rw [h1,h2,mean_const] at h
  exact h.symm

variable {D : Type} [Fintype D] [DecidableEq D]

def freq (v : I → D → ZMod q) : (D → ZMod q) →+ (I → ZMod q) where
  toFun t i := t ⬝ᵥ v i
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_dotProduct]

omit [NeZero q] [Fintype I] [DecidableEq D] in
@[simp] theorem freq_apply (v : I → D → ZMod q) (t : D → ZMod q) (i : I) :
    freq v t i = t ⬝ᵥ v i := rfl

def space (v : I → D → ZMod q) := (freq v).range

theorem Z_mean (v : I → D → ZMod q) (t : ℝ) :
    Z (space v) t = mean (fun u => Real.exp (-(t * cost (freq v u)))) := by
  classical
  let V := space v
  let : Fintype V := (freq v).fintypeRange
  let f := (freq v).rangeRestrict
  let z := fun x : I → ZMod q => Real.exp (-(t * cost x))
  have he := mean_surjection f (freq v).rangeRestrict_surjective (fun x => z x.val)
  refine Eq.trans ?_ he.symm
  let e : V ≃ members V :=
    ⟨fun x => ⟨x.val,mem_members.mpr x.property⟩,fun x => ⟨x.val,mem_members.mp x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  change (∑ x ∈ members V, z x) / (#(members V):ℝ) = mean (fun x : V => z x.val)
  rw [mean_equiv e (f := fun x => z x.val) (g := fun x => z x.val) (fun _ => rfl),mean, Nat.card_eq_fintype_card,
    Fintype.card_coe,← sum_attach]
  rfl

omit [NeZero q] [DecidableEq D] in
theorem pick_dot (u v : D → ZMod q) (b : Bool) :
    u ⬝ᵥ pick v b = (u ⬝ᵥ v) * fieldBit b := by cases b <;> simp [fieldBit]

omit [Fintype I] [NeZero q] [DecidableEq D] in
theorem freq_walk (v : I → D → ZMod q) (u : D → ZMod q) (S : Finset I)
    (x : I → Bool) :
    u ⬝ᵥ walk v S x = ∑ i ∈ S, freq v u i * fieldBit (x i) := by
  simp [walk,dotProduct_sum,pick_dot]

omit [DecidableEq D] [NeZero q] in
theorem freq_annihilated {v : I → D → ZMod q} {B : Sample I} (h : Equations v 0 B) :
    ∀ x ∈ space v, binary (ZMod q) B *ᵥ x = 0 := by
  rintro x ⟨u,rfl⟩
  funext i
  have ht := freq_walk v u univ (row i B)
  rw [h i,Pi.zero_apply,dotProduct_zero] at ht
  refine Eq.trans ?_ ht.symm
  apply sum_congr rfl
  intro j _
  cases hb : B s(i,j) <;> simp [binary,row,hb,fieldBit]

end Bernoulli.Spectrum
