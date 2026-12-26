module

public import Bernoulli.FewDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short label for the missing part of the cyclic subgroup
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

variable {x : I → Bool} {b : Bool}

variable {a r' L s g : ℕ}

/-- Data needed to separate the cyclic part of integer image vectors. -/
structure Labels (A : Mat I) (g : ℕ) where
  v : I → ℤ
  positive : 0 < g
  cover : CyclicCover A g v
  label : (I → ℤ) → Fin g
  matched : ∀ x y, label x = label y → ∃ a : I → ℤ, ∃ b : ℤ, A *ᵥ a + b • v = x - y

def datum (n u : ℕ) (A : Mat I) : Prop :=
  Aᵀ = A ∧ A.det ≠ 0 ∧ #A.det.natAbs.divisors ≤ 2^slots n u 3 ∧
    ∃ g ≤ limit n u, Nonempty (Labels A g)

omit [DecidableEq I] in
theorem tail_lift {A : Mat I} {v : I → ℤ} {d : ℤ}
    {y : Unit ⊕ I → ℤ} (a : I → ℤ) (b : ℤ) (he : A *ᵥ a + b • v = y ∘ inr) :
    ∃ z : Unit ⊕ I → ℤ, ∃ c : ℤ, augment A v d *ᵥ z +
      c • (Sum.elim (fun _ => 1) (fun _ => 0) : Unit ⊕ I → ℤ) = y := by
  let z := Sum.elim (fun _ : Unit => b) a
  let C := augment A v d
  refine ⟨z,y (inl ()) - (C *ᵥ z) (inl ()),?_⟩
  funext i
  cases i with
  | inl i =>
    change (C *ᵥ z) (inl ()) + (y (inl ()) - (C *ᵥ z) (inl ()))*1 = y (inl ())
    ring
  | inr i =>
    rw [Pi.add_apply,Pi.smul_apply,Sum.elim_inr,smul_eq_mul,mul_zero,add_zero]
    change ((augment A v d *ᵥ z) ∘ inr) i = _
    rw [aug_tail,add_comm]
    exact congrFun he i

noncomputable def labels_border (hb : ¬BitSingular B) (v : I → ℤ) (d : ℤ) :
    Labels (augment (intBits B) v d) (cyclicIndex B v) := by
  let H := plusOne B v
  have : Finite ((I → ℤ) ⧸ H) := finite_larger hb le_sup_left
  let e := Finite.equivFin ((I → ℤ) ⧸ H)
  refine ⟨_,cyclic_pos hb v,(basic_cover B v).border d,
    fun x => e (H.mkQ (x ∘ inr)),?_⟩
  intro x y he
  have ht : H.mkQ (x ∘ inr - y ∘ inr) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact e.injective he
  obtain ⟨_,⟨a,rfl⟩,b,hh⟩ := mem_grow.mp ((Quotient.mk_eq_zero H).mp ht)
  exact tail_lift a b hh

theorem datum_border (wz : Zone n l u) (A : Sample (Fin n)) (x : Fin n → Bool) (b : Bool)
    (hc : ¬BitSingular (border A (pack b x))) (he : ¬IndexFailure n u 0 A x)
    (ht : ¬ManyNew n u (border A (pack b x))) :
    datum n u (intBits (border A (pack b x))) := by
  simp only [IndexFailure,not_or,not_lt,add_zero] at he
  rw [ManyNew,core_border,not_le] at ht
  refine ⟨intBits_symmetric _,int_det_ne hc,wz.divisors_border A x b he.1 hc he.2 ht,
    _,he.2,?_⟩
  rw [intBits_border]
  exact ⟨labels_border he.1 (intCol x) _⟩

end Bernoulli.Frame
