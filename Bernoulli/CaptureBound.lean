module

public import Bernoulli.Capture
import Mathlib.Tactic.Positivity

/-!
# A union bound over the possible tuples
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Finset

theorem code_probability {Ω X : Type} [Finite Ω] {P : Ω → Prop} {Q : X → Prop}
    {E : X → Ω → Prop} {q c : ℝ} (hq : 0 ≤ q)
    (h : ∀ w, P w → ∃ x, Q x ∧ E x w)
    (he : ∀ x, Q x → prob (E x) ≤ q)
    (hc : ∀ (J : Type) [Finite J] [Nonempty J] (f : J → X),
      Function.Injective f → (∀ j, Q (f j)) → totalLog J ≤ c) :
    prob P ≤ Real.exp c * q := by
  classical
  by_cases hp : Nonempty (Subtype P)
  · choose f hf hg using fun w : Subtype P => h w.val w.property
    let S := Set.range f
    have : Nonempty S := (Set.range_nonempty f).to_subtype
    let : Fintype S := Fintype.ofFinite S
    have hs (j : S) : Q j.val := by
      obtain ⟨w,hw⟩ := j.property
      rw [← hw]
      exact hf w
    have ht := hc S Subtype.val Subtype.val_injective hs
    have hh : (#(univ : Finset S):ℝ) ≤ Real.exp c := by
      rw [card_univ,← Nat.card_eq_fintype_card]
      have hn : 0 < Nat.card S := Nat.card_pos
      exact (Real.log_le_iff_le_exp (by positivity)).mp ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hq)
    refine le_trans ?_ (prob_union_le univ (fun j : S => E j.val) q fun j _ => he j.val (hs j))
    exact prob_mono fun w hw => ⟨⟨f ⟨w,hw⟩,⟨⟨w,hw⟩,rfl⟩⟩,mem_univ _,hg ⟨w,hw⟩⟩
  rw [prob_of_empty (P := P) (fun w hw => hp ⟨⟨w,hw⟩⟩)]
  positivity

variable {n a b H m k K d t : ℕ}

theorem captured_bound (ha : 0 < a) (h : Parameters n b H m k K) (d t : ℕ) :
    prob (Captured (I := Fin n) a b H t d) ≤
      Real.exp (encodingCost n t b H m k K (2 * d * Real.log b)) *
        (1/2:ℝ)^((n-d)*(d/2/200000)) := by
  let Q := fun x : Fin t → Fin n → ℤ => (∀ j i, |x j i| ≤ (H:ℤ)) ∧
    finrank ℤ (recover a x) = d ∧ charge b (recover a x) ≤ 2 * (d:ℝ) * Real.log b
  let E := fun (x : Fin t → Fin n → ℤ) (A : Sample (Fin n)) =>
    d/2 ≤ defect (normalForm (recover a x) (bits A))
  apply code_probability (Q := Q) (E := E) (by positivity)
  · rintro A ⟨x,h1,h2,h3,h4⟩
    exact ⟨x,⟨h1,h2,h3⟩,h4⟩
  · intro x hx
    let U := recover a x
    have hn := normal_rank U
    rw [Fintype.card_fin] at hn
    have hh : finrank ℤ U = d := hx.2.1
    have ht := compression_large (intFrame (normalGrid U)) (realFrame_injective _) (d/2)
    rw [Fintype.card_fin] at ht
    rw [show n-d = finrank ℤ (normalGrid U) by omega]
    exact ht
  · intro J _ _ f hi hf
    have ht := encode h (x := f) (fun j => (hf j).1) hi (P := 2 * d * Real.log b)
      (fun j => ⟨recover a (f j),fun i => (minimum_spec _ ha).1
        (Submodule.subset_span ⟨i,rfl⟩),(hf j).2.2⟩)
    rw [Fintype.card_fin] at ht
    exact ht

end Bernoulli.Parity
