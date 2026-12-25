module

public import Bernoulli.GiantStep
import Mathlib.Tactic.Positivity

/-!
# Modular kernel vectors with a zero coordinate

Removing a zero coordinate leaves a nonzero modular kernel vector on
the core. A successful test of that kernel thus requires the old corank
to be at least two.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Finset

variable {ι κ K : Type} [Fintype ι] [Fintype κ] {q Q k n : ℕ}

def GiantZeroAt (Q : ℕ) (i : ι) (A : Sample ι) : Prop :=
  ∃ q : ℕ, Q < q ∧ q.Prime ∧ ∃ v : ι → ZMod q, v ≠ 0 ∧
    binary (ZMod q) A *ᵥ v = 0 ∧ v i = 0

def GiantZero (Q : ℕ) (A : Sample ι) : Prop :=
  ∃ i, GiantZeroAt Q i A

theorem binary_null_relabel [Ring K] (e : κ ≃ ι) {A : Sample ι} {v : ι → K}
    (hv : binary K A *ᵥ v = 0) : binary K (relabel e A) *ᵥ (v ∘ e) = 0 := by
  funext i
  change (∑ k : κ, binary K A (e i) (e k) * v (e k)) = 0
  rw [Equiv.sum_comp e (fun j => binary K A (e i) j * v j)]
  exact congrFun hv (e i)

omit [Fintype ι] [Fintype κ] in
theorem comp_zero_inj [Zero K] (e : κ ≃ ι) {v : ι → K} (h : v ≠ 0) : v ∘ e ≠ 0 := by
  intro he
  apply h
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

theorem giant_zero_relabel (e : κ ≃ ι) (A : Sample ι) (j : κ) :
    GiantZeroAt Q (e j) A ↔ GiantZeroAt Q j (relabel e A) := by
  constructor
  · rintro ⟨p,hq,hp,v,hn,hv,hj⟩
    exact ⟨p,hq,hp,v ∘ e,comp_zero_inj e hn,binary_null_relabel e hv,hj⟩
  rintro ⟨p,hq,hp,v,hn,hv,hj⟩
  refine ⟨p,hq,hp,v ∘ e.symm,comp_zero_inj e.symm hn,?_,by simpa using hj⟩
  have he := binary_null_relabel e.symm hv
  rwa [show relabel e.symm (relabel e A) = A from (relabel e).left_inv A] at he

theorem giant_zero_point [DecidableEq ι] {B : Sample ι} {x : ι → Bool} {b : Bool}
    (h : GiantZeroAt Q (inl ()) (border B (pack b x))) :
    GiantDefect Q 1 B ∨ GiantMiss Q B x := by
  obtain ⟨p,hq,hp,v,hn,hv,hj⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  let D := binary (ZMod p) B
  let y := wordVec (ZMod p) x
  let a := pick (1:ZMod p) b
  rw [binary_border] at hv
  have hl : 0 < defect (augment D y a) :=
    defect_pos.mpr (exists_mulVec_eq_zero_iff.mp ⟨v,hn,hv⟩)
  have ht := augment_tail (B := D) (y := y) (a := a) v
  change augment D y a *ᵥ v = 0 at hv
  rw [hv,hj,zero_smul,zero_add] at ht
  have he : v ∘ inr ≠ 0 := by
    intro hz
    apply hn
    funext i
    rcases i with ⟨⟨⟩⟩ | i
    · exact hj
    · exact congrFun hz i
  by_cases hd : 1 < defect D
  · exact Or.inl ⟨p,hp,hq,hd⟩
  refine Or.inr ⟨p,hq,hp,exists_mulVec_eq_zero_iff.mp ⟨_,he,ht.symm⟩,?_⟩
  intro w hw
  by_contra h
  have hh : defect (augment D y a) < defect D := augment_drop (binary_transpose B) hw h a
  omega

theorem giant_zero_step (hQ : (n+1)^(4*k) ≤ Q) :
    prob (GiantZero Q (ι := Fin (n+1))) ≤ ((n:ℝ)+1) *
      (prob (GiantDefect Q 1 (ι := Fin n)) +
      (prob (BitSingular (ι := Fin n)) + (n:ℝ)^2 * (1/2:ℝ)^k)) := by
  suffices h : prob (GiantZeroAt Q (inl () : Unit ⊕ Fin n)) ≤
      prob (GiantDefect Q 1 (ι := Fin n)) +
      (prob (BitSingular (ι := Fin n)) + (n:ℝ)^2 * (1/2:ℝ)^k) by
    have he (i : Fin (n+1)) : prob (GiantZeroAt Q i) = prob (GiantZeroAt Q (inl () : Unit ⊕ Fin n)) := by
      exact prob_equiv (relabel (moveFirst i)) fun A => by
        simpa only [moveFirst_inl] using giant_zero_relabel (Q := Q) (moveFirst i) A (inl ())
    have hb := prob_union_le univ (GiantZeroAt Q (ι := Fin (n+1))) _ (fun i _ => (he i).le.trans h)
    simp only [mem_univ,true_and,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hb
    exact hb
  rw [prob_border]
  refine (mean_mono (g := fun _ => prob (GiantDefect Q 1 (ι := Fin n)) +
    (prob (BitSingular (ι := Fin n)) + (n:ℝ)^2 * (1/2:ℝ)^k)) ?_).trans (mean_const _).le
  intro b
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (prob_fst (GiantDefect Q 1 (ι := Fin n))).le (giant_miss_total hQ)))
  exact prob_mono fun _ h => giant_zero_point h

end Bernoulli
