module

public import Bernoulli.Sample

/-!
# Signed row equalities

We count the samples with one fixed signed equality by deleting one endpoint.
The deleted diagonal is determined by the other endpoint's diagonal.
-/

@[expose] public section

namespace Bernoulli

variable {ι : Type}

/-- A specified signed row equality. The bit chooses the common sign. -/
def Match (i j : ι) (b : Bool) (A : Sample ι) : Prop :=
  ∀ k, A s(i,k) = (b ^^ A s(j,k))

variable {i j k l : ι} {b c : Bool} {A : Sample ι}

theorem Match.swap (h : Match i j b A) : Match j i b A := by
  intro k
  rw [h k, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem Match.unique (h : Match i j b A) (g : Match i j c A) : b = c := by
  have e : (b ^^ A s(j,i)) = (c ^^ A s(j,i)) := (h i).symm.trans (g i)
  cases t : A s(j,i) <;> simp [t] at e <;> exact e

theorem match_iff_row : Match i j b A ↔ mat A i = sign b • mat A j := by
  rw [funext_iff]
  unfold Match
  apply forall_congr'
  intro k
  rw [Pi.smul_apply, smul_eq_mul, mat_entry, mat_entry, ← sign_mul]
  exact sign_injective.eq_iff.symm

theorem repeated_iff_match : Repeated A ↔ ∃ i j : ι, i ≠ j ∧ ∃ b, Match i j b A := by
  simp only [Repeated, match_iff_row, Bool.exists_bool, sign_false, sign_true,
    one_smul, neg_smul]

theorem Repeated.singular [Fintype ι] [DecidableEq ι] (h : Repeated A) : Singular A := by
  obtain ⟨i,j,hij,b,hb⟩ := repeated_iff_match.mp h
  have e := match_iff_row.mp hb
  unfold Singular
  calc
    _ = ((mat A).updateRow i (sign b • mat A j)).det := by
      rw [← e, Matrix.updateRow_eq_self]
    _ = 0 := by
      rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero hij.symm, mul_zero]

theorem Match.diagonal (h : Match i j b A) : A s(i,i) = A s(j,j) := by
  rw [h i, Sym2.eq_swap (a := j) (b := i), h j, ← Bool.xor_assoc,
    Bool.xor_self, Bool.false_xor]

variable [DecidableEq ι]

/-- The only possible replacement row for a given signed equality. -/
def forced (i : ι) (j : Rest i) (b : Bool) (B : Sample (Rest i)) (k : ι) : Bool :=
  if h : k = i then B s(j,j) else b ^^ B s(j,⟨k,h⟩)

theorem match_restore (i : ι) (j : Rest i) (b : Bool) (B : Sample (Rest i)) :
    Match i j.val b (restore i B (forced i j b B)) := by
  intro k
  rw [restore_row]
  by_cases hk : k = i
  · subst k
    rw [restore_col]
    simp [forced, j.property]
  · rw [restore_ne i _ _ j.property hk]
    simp [forced, hk]

theorem Match.forced_row (h : Match i j b A) (hij : i ≠ j) :
    forced i ⟨j,hij.symm⟩ b (erase i A) = row i A := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [forced, dite_eq_left rfl, erase_apply, row]
    exact h.diagonal.symm
  · simp only [forced, dite_eq_right hk, erase_apply, row]
    exact (h k).symm

/-- Deletion is bijective on the samples satisfying one signed equality. -/
def matchEquiv (hij : i ≠ j) (b : Bool) :
    {A : Sample ι // Match i j b A} ≃ Sample (Rest i) where
  toFun a := erase i a.val
  invFun B := ⟨restore i B (forced i ⟨j,hij.symm⟩ b B),
    match_restore i ⟨j,hij.symm⟩ b B⟩
  left_inv a := Subtype.ext (by
    change restore i (erase i a.val) (forced i ⟨j,hij.symm⟩ b (erase i a.val)) = a.val
    rw [a.property.forced_row hij, restore_erase])
  right_inv B := erase_restore _ _ _

omit [DecidableEq ι] in
theorem match_card (hij : i ≠ j) (b : Bool) :
    Nat.card {A : Sample ι // Match i j b A} = Nat.card (Sample (Rest i)) := by
  classical
  exact Nat.card_congr (matchEquiv hij b)

omit [DecidableEq ι] in
theorem Match.erase_iff (h : Match i j b A) (hij : i ≠ j) (hk : k ≠ i) (hl : l ≠ i) :
    Match k l c A ↔ Match (⟨k,hk⟩ : Rest i) ⟨l,hl⟩ c (erase i A) := by
  constructor
  · exact fun e a => e a.val
  · intro e a
    by_cases ha : a = i
    · subst a
      have g : A s(k,j) = (c ^^ A s(l,j)) := e ⟨j,hij.symm⟩
      rw [Sym2.eq_swap (a := k) (b := i), Sym2.eq_swap (a := l) (b := i),
        h k, h l, Sym2.eq_swap (a := j) (b := k), Sym2.eq_swap (a := j) (b := l),
        g, Bool.xor_left_comm]
    · exact e ⟨a,ha⟩

/- Two constraints still cost the expected number of bits if `j` is also
one endpoint of the second pair. -/
omit [DecidableEq ι] in
theorem two_match_card (hij : i ≠ j) (hkl : k ≠ l) (hk : k ≠ i) (hl : l ≠ i)
    (b c : Bool) :
    Nat.card {A : Sample ι // Match i j b A ∧ Match k l c A} =
      Nat.card (Sample (Rest (⟨k,hk⟩ : Rest i))) := by
  classical
  let k' : Rest i := ⟨k,hk⟩
  let l' : Rest i := ⟨l,hl⟩
  have h' : k' ≠ l' := fun e => hkl (congrArg Subtype.val e)
  rw [← match_card h' c]
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (Match i j b) (Match k l c)).symm.trans ?_
  exact Equiv.subtypeEquiv (matchEquiv hij b)
    (fun a => a.property.erase_iff hij hk hl)

end Bernoulli
