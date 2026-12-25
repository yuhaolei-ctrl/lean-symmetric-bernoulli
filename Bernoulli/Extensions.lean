module

public import Bernoulli.Schur
public import Bernoulli.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An exact first-moment formula for columns

A restriction on the newly adjoined column is an arbitrary predicate `T`.
In particular it may restrict the length of `B⁻¹x` and exclude old columns.
The count is zero by definition on singular cores. Each admissible column
costs exactly `n + 1` bits: the column and its unique diagonal bit.
-/

@[expose] public section

namespace Bernoulli

open Sum

variable {ι : Type}

/-- A test applied to the core and cross column. -/
abbrev Test (ι : Type) := Sample ι → (ι → Bool) → Prop

variable [Fintype ι] [DecidableEq ι]

/-- An admissible column passes the test and has a bit-valued quadratic form. -/
def Admissible (T : Test ι) (B : Sample ι) (x : ι → Bool) : Prop :=
  ¬BitSingular B ∧ T B x ∧ ∃ a, bit a = quad B x

/-- Number of admissible columns, zero on singular cores. -/
noncomputable def countCols (T : Test ι) (B : Sample ι) : ℕ :=
  Nat.card {x // Admissible T B x}

/-- Expected number of admissible columns of a uniform core. -/
noncomputable def avgCols (T : Test ι) : ℝ := mean fun B => (countCols T B : ℝ)

/-- Event in the full row, including the diagonal entry. -/
def Fits (T : Test ι) (B : Sample ι) (u : Unit ⊕ ι → Bool) : Prop :=
  ¬BitSingular B ∧ T B (cross u) ∧ BitSingular (border B u)

/-- The exposed first position passes the test and leaves an invertible core. -/
def FitsFirst (T : Test ι) (A : Sample (Unit ⊕ ι)) : Prop :=
  Fits T (core A) (headRow A)

/-- Insert `i` before the other indices in their natural order. -/
def moveFirst {n : ℕ} (i : Fin (n+1)) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  (Equiv.sumComm Unit (Fin n)).trans
    ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' i).symm)

@[simp] theorem moveFirst_inl {n : ℕ} (i : Fin (n+1)) :
    moveFirst i (inl ()) = i := finSuccEquiv'_symm_none i

@[simp] theorem moveFirst_inr {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    moveFirst i (inr j) = i.succAbove j := finSuccEquiv'_symm_some i j

/-- The event for a specified deletion index. -/
def FitsAt {n : ℕ} (T : Test (Fin n)) (i : Fin (n+1)) (A : Sample (Fin (n+1))) : Prop :=
  FitsFirst T (relabel (moveFirst i) A)

variable {B : Sample ι} {u : Unit ⊕ ι → Bool} {T : Test ι}

theorem Fits.admissible (h : Fits T B u) : Admissible T B (cross u) :=
  ⟨h.1, h.2.1, u (inl ()), (bit_border_singular h.1).mp h.2.2⟩

theorem fits_row_unique {v : Unit ⊕ ι → Bool} (hu : Fits T B u) (hv : Fits T B v)
    (h : cross u = cross v) : u = v := by
  have eu := (bit_border_singular hu.1).mp hu.2.2
  have ev := (bit_border_singular hv.1).mp hv.2.2
  rw [h] at eu
  have hd := bit_injective (eu.trans ev.symm)
  calc
    u = pack (u (inl ())) (cross u) := (pack_cross _).symm
    _ = v := by rw [hd,h,pack_cross]

/-- Forget the uniquely determined diagonal bit. -/
noncomputable def fitsEquiv (T : Test ι) (B : Sample ι) :
    {u // Fits T B u} ≃ {x // Admissible T B x} := by
  let f : {u // Fits T B u} → {x // Admissible T B x} :=
    fun u => ⟨cross u.val, u.property.admissible⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun u v h => Subtype.ext (fits_row_unique u.property v.property
        (congrArg (fun x : {x // Admissible T B x} => x.val) h))
    · rintro ⟨x,hB,hT,a,ha⟩
      refine ⟨⟨pack a x,hB,hT,(bit_border_singular hB).mpr ha⟩,rfl⟩
  exact Equiv.ofBijective f hf

@[simp] theorem fitsEquiv_apply (T : Test ι) (B : Sample ι) (u : {u // Fits T B u}) :
    (fitsEquiv T B u).val = cross u.val := rfl

theorem card_fits (T : Test ι) (B : Sample ι) :
    Nat.card {u // Fits T B u} = countCols T B :=
  Nat.card_congr (fitsEquiv T B)

theorem prob_fits (T : Test ι) (B : Sample ι) :
    prob (Fits T B) = (1/2 : ℝ)^(Fintype.card ι + 1) * countCols T B := by
  rw [prob, card_fits, Nat.card_fun, Nat.card_eq_fintype_card (α := Unit ⊕ ι)]
  simp only [Fintype.card_sum, Fintype.card_unit, add_comm 1 (Fintype.card ι), Nat.card_eq_fintype_card
    (α := Bool), Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, one_pow, one_div, div_eq_inv_mul]

theorem prob_fitsFirst (T : Test ι) :
    prob (FitsFirst T) = (1/2 : ℝ)^(Fintype.card ι + 1) * avgCols T := by
  rw [prob_equiv (borderEquiv ι) (P := FitsFirst T)
    (Q := fun p => Fits T p.1 p.2) (fun _ => Iff.rfl), prob_prod (Fits T)]
  simp_rw [prob_fits]
  exact mean_const_mul _ _

theorem prob_fitsAt {n : ℕ} (T : Test (Fin n)) (i : Fin (n+1)) :
    prob (FitsAt T i) = (1/2 : ℝ)^(n+1) * avgCols T := by
  rw [prob_equiv (relabel (moveFirst i)) (P := FitsAt T i)
    (Q := FitsFirst T) (fun _ => Iff.rfl), prob_fitsFirst, Fintype.card_fin]

theorem avgCols_nonneg (T : Test ι) : 0 ≤ avgCols T := mean_nonneg fun _ => Nat.cast_nonneg _

theorem countCols_mono {S T : Test ι} (h : ∀ B x, S B x → T B x) (B : Sample ι) :
    countCols S B ≤ countCols T B := by
  apply Nat.card_le_card_of_injective
    (fun x : {x // Admissible S B x} =>
      (⟨x.val,x.property.1,h _ _ x.property.2.1,x.property.2.2⟩ : {x // Admissible T B x}))
  intro x y e
  exact Subtype.ext (congrArg (fun u : {x // Admissible T B x} => u.val) e)

theorem avgCols_mono {S T : Test ι} (h : ∀ B x, S B x → T B x) : avgCols S ≤ avgCols T :=
  mean_mono fun B => Nat.cast_le.mpr (countCols_mono h B)

end Bernoulli
