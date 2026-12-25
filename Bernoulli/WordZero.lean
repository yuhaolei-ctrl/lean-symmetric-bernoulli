module

public import Bernoulli.WordPair
import Mathlib.Tactic.Linarith

/-!
# A totally isotropic sublattice from a package of digit words
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {J U : Type} {n b u k m : ℕ} {B : Sample (Fin n)}
  {X : J → Fin n → ℤ} {S : Set J} {c : ℝ}

noncomputable def paritySpend (n u : ℕ) :=
  (↑(Nat.log 2 (4 * Bulk.cap n u) + 1) : ℝ) * stepCost n (4 * Bulk.cap n u) (5*u)

noncomputable def wordAlphabet (k : ℕ) := Real.log (2*(((2*(k+k)):ℕ):ℝ)+1)

theorem translate_words [Finite U] [Nonempty U] (hB : ¬BitSingular B)
    (q : Fin n → ℤ) (hg : Cleared B (cyclicIndex B q ^ 2) (lattice X S))
    (hc : 0 ≤ c) (hp : PairBound B X c)
    (hk : (2*(k:ℝ))^2 * c * ((2:ℝ)^u)^110 ≤ n)
    (v : U → lattice X S) (hi : Function.Injective v) (hv : ∀ i, Mixture X S k (v i).val) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (z : T → Fin n → ℤ) (M : Matrix T T ℤ),
      Function.Injective z ∧ (∀ t, z t ∈ lattice X S) ∧ (∀ t, Mixture X S (k+k) (z t)) ∧
      Pairs z (bits B)⁻¹ M ∧ (∀ i j, |M i j| ≤ (Bulk.cap n u:ℤ)) ∧
      totalLog U ≤ totalLog T + 3*logIndex B q := by
  classical
  let L := lattice X S
  obtain ⟨T,⟨j,hj⟩,hl,he⟩ := integral_slice hB q hg (fun i => (v i).val) (fun i => (v i).property)
  let a : T := ⟨j,hj⟩
  let z := fun i : T => (v i).val - (v a).val
  have hm (i : T) : z i ∈ L := L.sub_mem (v i).property (v a).property
  have hw (i : T) : Mixture X S (k+k) (z i) := (hv i).sub (hv a)
  have hh (i j : T) : Whole (dualPair B (z i) (z j)) := he i i.property a a.property _ (hm j)
  choose M hM using hh
  refine ⟨T,Fintype.ofFinite T,⟨a⟩,z,Matrix.of M,?_,hm,hw,hM,?_,hl⟩
  · intro s t ht
    exact Subtype.ext (hi (Subtype.ext (sub_left_inj.mp ht)))
  · exact fun i j => word_pair_bound (hw i) (hw j) hc hp hk (hM i j)

theorem word_zero (hB : ¬BitSingular B) (q : Fin n → ℤ)
    (hg : Cleared B (cyclicIndex B q ^ 2) (lattice X S)) (hx : ∀ j i, |X j i| ≤ 1)
    (hc : 0 ≤ c) (hp : PairBound B X c)
    (hk : (2*(wordLength b m:ℝ))^2 * c * ((2:ℝ)^u)^110 ≤ n)
    (a : S) (h : Spread (residues X a) ((1/2:ℝ)^b) 1) :
    ∃ V ≤ lattice X S, Isotropic (bits B)⁻¹ V ∧
      m * digitLog (finrank ℤ (lattice X S)) b ≤
        finrank ℤ V * wordAlphabet (wordLength b m) + paritySpend n u + 3*logIndex B q := by
  classical
  obtain ⟨U,hU,hU',v,hi,hv,hl⟩ := word_pack a h m
  obtain ⟨T,hT,hT',z,M,hz,hm,hw,hp',hb,he⟩ := translate_words hB q hg hc hp hk v hi hv
  have hr := hp'.rank
  rw [Fintype.card_fin] at hr
  obtain ⟨W,⟨j,hj⟩,hh,h0⟩ := zero_block (5*u) M hb hr
  refine ⟨lattice z W,?_,hp'.isotropic h0,?_⟩
  · apply span_le.mpr
    rintro _ ⟨s,_,t,_,rfl⟩
    exact Submodule.sub_mem _ (hm s) (hm t)
  · have ht := box_log_rank (fun i => (hw i).bound hx) hz (a := (⟨j,hj⟩ : W))
    exact hl.trans (he.trans (add_le_add (hh.trans (add_le_add ht le_rfl)) le_rfl))

end Bernoulli.Parity
